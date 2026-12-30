#!/usr/bin/env python3
"""Independent exact check of Upper1-v2 finite certificates.

Written from the mathematical specification, not by copying large.py /
audit.py / finite.py / blocks.py:
  * threshold vectors built by grouping equal rational thresholds;
  * carry closures built by BFS and then verified closed under all
    allowed transitions;
  * prefix compatibility by exact rational interval intersection;
  * suffix digits via modular exponentiation pow(a,k,10^(j+1));
  * finite-N intervals via bisection on the monotone predicate
    b_k(r) >= i, representative test via first term >= lo;
  * boundary-case tests at the end.
Exact integer / Fraction arithmetic only. No floats.
"""
from fractions import Fraction as Fr
from math import comb, isqrt
from collections import deque

KS = list(range(1, 15))
G = {k: comb(k, 2) for k in KS}
LIMIT = Fr(27, 20)
EPS = Fr(1, 10**8)


def digit(z, j):
    return (z // 10**j) % 10


# ---------- A4: threshold groups ----------
def threshold_vectors():
    # group events by distinct threshold value
    groups = {}
    for k in range(2, 15):
        i = 1
        while Fr(i, G[k]) <= LIMIT:
            groups.setdefault(Fr(i, G[k]), []).append(k)
            i += 1
    xs = sorted(groups)
    vec = [0] * 14
    out = [(Fr(0), tuple(vec))]
    for x in xs:
        for k in sorted(groups[x], reverse=True):  # descending k
            vec[k - 1] += 1
            out.append((x, tuple(vec)))
    return xs, groups, out


def check_thresholds():
    xs, groups, V = threshold_vectors()
    # separation of distinct thresholds (incl. 0 and LIMIT) > EPS
    pts = sorted(set([Fr(0), LIMIT] + xs))
    min_gap = min(b - a for a, b in zip(pts, pts[1:]))
    assert min_gap > EPS, min_gap
    # nearest threshold strictly above LIMIT, over all i,k
    above = min(Fr(i, G[k]) for k in range(2, 15)
                for i in range(1, 3 * G[k] + 1) if Fr(i, G[k]) > LIMIT)
    assert above - LIMIT > EPS, above
    # vector coordinates equal floor(G_k * x) adjusted for partial group:
    # after full group at x, coordinate k must be #{i: i/G_k <= x}
    idx = 0
    for x in xs:
        for _ in groups[x]:
            idx += 1
        full = V[idx][1]
        for k in range(2, 15):
            expect = int(x * G[k])  # floor for x>=0
            assert full[k - 1] == expect, (x, k, full)
    assert V[-1][1][13] == 122  # b_14 max
    assert all(v[0] == 0 for _, v in V)  # b_1 = 0
    print(f"thresholds distinct_x_incl0={len(xs)+1} vectors={len(V)} "
          f"min_gap={min_gap} nearest_above_limit={above}")
    return V


# ---------- B2: carry closure (BFS + closedness verification) ----------
def carry_step(state, d, mults):
    """state[i] = carry for multiplier mults[i]; digit d of r.
    Returns next state or None if some digit would be 7."""
    nxt = []
    for t, m in zip(state, mults):
        v = t + m * d
        if v % 10 == 7:
            return None
        nxt.append(v // 10)
    return tuple(nxt)


def closure_bfs(start, mults):
    seen = {start}
    q = deque([start])
    while q:
        s = q.popleft()
        for d in range(10):
            u = carry_step(s, d, mults)
            if u is not None and u not in seen:
                seen.add(u)
                q.append(u)
    # verify closedness independently of BFS order
    for s in seen:
        for d in range(10):
            u = carry_step(s, d, mults)
            assert u is None or u in seen
    return seen


def prefixes_for(start, mults=KS):
    states = closure_bfs(start, mults)
    out = []
    for p in range(1000, 10000):
        if any(all('7' not in str(k * p + s) for k, s in zip(mults, st))
               for st in states):
            out.append(p)
    return states, out


def compatible(p, lo, hi):
    for e in range(6, 11):
        cap = Fr(27, 200) if e % 2 else Fr(27, 20)
        left = max(lo, Fr(p * p, 10**e))
        right = min(hi, cap, Fr((p + 1) ** 2, 10**e))
        if left <= right:
            return True
    return False


# ---------- B1/B4: suffix search for N>=26 ----------
def suffix_empty(bvec, lo, hi, prefix_cache):
    """True iff non-special residues die within 26 digits.
    Returns (empty, death_digit_index_or_None, max_level_size)."""
    level = {0}
    max_size = 1
    for j in range(26):
        mod = 10**(j + 1)
        nxt = set()
        for a in level:
            for d in range(1 if j == 0 else 0, 10):
                v = a + d * 10**j
                if j >= 9 and v % 10**10 == 2:
                    continue  # special branch, handled in C
                ok = True
                for k in KS:
                    if digit(k * v + bvec[k - 1], j) == 7:
                        ok = False
                        break
                    if (pow(v, k, mod) // 10**j) % 10 == 7:
                        ok = False
                        break
                if ok:
                    nxt.add(v)
        level = nxt
        max_size = max(max_size, len(level))
        if not level:
            return True, j, max_size
        if j == 2 and lo >= Fr(1, 100):
            kept = set()
            for a in level:
                t = tuple((k * a + bvec[k - 1]) // 1000 for k in KS)
                if t not in prefix_cache:
                    prefix_cache[t] = prefixes_for(t)[1]
                if any(compatible(p, lo, hi) for p in prefix_cache[t]):
                    kept.add(a)
            level = kept
            if not level:
                return True, j, max_size
    return False, None, max_size


def check_large(V):
    cache = {}
    worst = 0
    deaths = {}
    for idx, (x, bvec) in enumerate(V):
        hi = V[idx + 1][0] if idx + 1 < len(V) else LIMIT
        lo = x - EPS
        empty, death, mx = suffix_empty(bvec, lo, hi, cache)
        assert empty, (idx, x, bvec)
        deaths[death] = deaths.get(death, 0) + 1
        worst = max(worst, mx)
    print(f"large vectors_checked={len(V)} all_empty=True "
          f"max_level_size={worst} distinct_carry_starts={len(cache)} "
          f"death_digit_hist={sorted(deaths.items())}")
    # zero-carry regression values
    states, prefs = prefixes_for(tuple([0] * 14))
    print(f"zero_carry states={len(states)} prefixes={len(prefs)} "
          f"in_[2100,2400)={sum(1 for p in prefs if 2100 <= p < 2400)}")
    assert len(states) == 12 and len(prefs) == 49
    assert not any(2100 <= p < 2400 for p in prefs)


# ---------- C: special branch ----------
def check_special():
    F = [k * 2**(k - 1) for k in KS]
    H = [comb(k, 2) * 2**max(k - 2, 0) for k in KS]
    M = KS + F
    states = closure_bfs(tuple([0] * 28), M)
    assert all(t[i] < M[i] for t in states for i in range(28))
    print(f"special states={len(states)}")
    assert len(states) == 50
    # residues a mod 10^j with clean digits of M_i*a, units digit != 0
    level = {0}
    six = ten = None
    for j in range(10):
        nxt = set()
        for a in level:
            for d in range(1 if j == 0 else 0, 10):
                v = a + d * 10**j
                if all(digit(m * v, j) != 7 for m in M):
                    nxt.add(v)
        level = nxt
        if j == 5:
            six = sorted(level)
        if j == 9:
            ten = sorted(level)
    print(f"special six={six} ten_count={len(ten)} ten={ten}")
    assert six == [203204, 403204] and len(ten) == 9
    # 450 pairs (a residue, state): c search must die within 10 digits
    pairs = 0
    for a in ten:
        for t in states:
            pairs += 1
            clevel = {0}
            for j in range(10):
                cnxt = set()
                for c in clevel:
                    for d in range(10):
                        v = c + d * 10**j
                        if all(digit(k * v + t[k - 1], j) != 7 and
                               digit(F[k - 1] * v + H[k - 1] * a * a
                                     + t[13 + k], j) != 7
                               for k in KS):
                            cnxt.add(v)
                clevel = cnxt
                if not clevel:
                    break
            assert not clevel, (a, t, clevel)
    print(f"special pairs_checked={pairs} all_empty=True PASS")


# ---------- D: finite N=1..25 ----------
def b_of(N, k, r):
    U = 10**N
    return (U + r)**k // U**(k - 1) - U - k * r


def first_ge(N, k, i, L):
    """First r in [0,L] with b_k(r) >= i, assuming b_k(L) >= i >= 1.
    Bisection on monotone predicate, invariant b(lo)<i<=b(hi)."""
    lo, hi = 0, L
    assert b_of(N, k, lo) < i <= b_of(N, k, hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if b_of(N, k, mid) >= i:
            hi = mid
        else:
            lo = mid
    return hi


def check_finite():
    total_intervals = 0
    total_direct = 0
    rows = []
    for N in range(1, 26):
        U = 10**N
        bound_num = 27 * 10**(2 * (N // 2))  # 20 r^2 <= bound_num
        L = isqrt(bound_num // 20)
        assert 20 * L * L <= bound_num < 20 * (L + 1) ** 2
        cuts = {1, L + 1}
        for k in KS:
            for i in range(1, b_of(N, k, L) + 1):
                cuts.add(first_ge(N, k, i, L))
        cuts = sorted(cuts)
        # partition of [1, L+1)
        assert cuts[0] == 1 and cuts[-1] == L + 1
        assert all(a < b for a, b in zip(cuts, cuts[1:]))
        direct = 0
        for lo, hi in zip(cuts, cuts[1:]):
            bvec = [b_of(N, k, lo) for k in KS]
            assert bvec == [b_of(N, k, hi - 1) for k in KS]
            level = {0}
            j = 0
            while 10**j < hi and level:
                mod = 10**(j + 1)
                nxt = set()
                for a in level:
                    for d in range(1 if j == 0 else 0, 10):
                        v = a + d * 10**j
                        if v >= hi:
                            continue
                        # representative in [lo,hi): first >= lo, == v (mod)
                        if v >= lo:
                            rep = v
                        else:
                            rep = v + ((lo - v + mod - 1) // mod) * mod
                        if rep >= hi:
                            continue
                        if all(digit(k * v + bvec[k - 1], j) != 7 and
                               (pow(v, k, mod) // 10**j) % 10 != 7
                               for k in KS):
                            nxt.add(v)
                level = nxt
                j += 1
            for v in level:
                assert lo <= v < hi
                assert any('7' in str((U + v)**k) for k in KS), (N, v)
                direct += 1
        rows.append((N, L, len(cuts) - 1, direct))
        total_intervals += len(cuts) - 1
        total_direct += direct
        print(f"finite N={N} L={L} intervals={len(cuts)-1} direct={direct}")
    print(f"finite total_intervals={total_intervals} "
          f"total_direct={total_direct}")
    assert total_intervals == 5703 and total_direct == 485
    assert rows[-1] == (25, 1161895003862, 51, 52)
    return rows


# ---------- boundary tests ----------
def boundary_tests():
    # N=1: only r=1; seven appears (k=6: 11^6=1771561)
    assert 20 * 1 <= 27 and 20 * 4 > 27
    assert '7' in str(11**6)
    # N=0 excluded: r=1, n=2, no seven in 2^1..2^14
    assert all('7' not in str(2**k) for k in KS)
    # r=2 special: (10^26+2)^9 block coefficient 672 at U^6
    U = 10**26
    n9 = (U + 2)**9
    assert (n9 // U**6) % U == 672
    assert sum(comb(9, j) * 2**j for j in range(10)) == 3**9 < U
    # b_k formula vs expansion, k=1,2,14, random-ish exact values
    for N, r in [(26, 10**12 + 3), (27, 123456789), (25, 1161895003862)]:
        U = 10**N
        for k in [1, 2, 14]:
            b = b_of(N, k, r)
            s = sum(Fr(comb(k, j) * r**j, U**(j - 1)) for j in range(2, k + 1))
            assert b == int(s), (N, r, k, b, s)  # floor, s>=0
            assert b >= 0
    # trailing zeros normalization preserves bound, both parities
    for N in range(2, 40):
        for r in [10, 20, 130, 1000]:
            if 20 * r * r <= 27 * 10**(2 * (N // 2)):
                assert 20 * (r // 10)**2 <= 27 * 10**(2 * ((N - 1) // 2))
    # delta bound exact: q*2^14*y < eps at extremes
    assert Fr(27, 20) * 2**14 * Fr(12, 10**14) < EPS
    # y bound at N=26: y^2 <= 27/20 * 10^-26 < (12/10^14)^2
    assert Fr(27, 20) * Fr(1, 10**26) < Fr(12, 10**14)**2
    # equal thresholds: groups with >1 k exist; order descending matters
    xs, groups, V = threshold_vectors()
    multi = {x: ks for x, ks in groups.items() if len(ks) > 1}
    print(f"boundary multi_threshold_groups={len(multi)} "
          f"max_group={max(len(v) for v in groups.values())}")
    # l = 1/100 boundary: e=10 impossible, e=6..9 possible range logic
    # q>=1/100 and q<(p+1)^2/10^10<=1/100 contradiction (strict)
    assert Fr(10000**2, 10**10) == Fr(1, 100)
    # D=10 block formulas, exact, random a,c
    import random
    rng = random.Random(20261230)
    for D in [10, 11]:
        B = 10**D
        for _ in range(20):
            a = rng.randrange(1, B)
            if a % 10 == 0:
                a += 1
            c = rng.randrange(0, 10**6)
            r = 2 + B * a + B * B * c
            for k in KS:
                F = k * 2**(k - 1)
                H = comb(k, 2) * 2**max(k - 2, 0)
                # second block of r^k: expression determines lower 10
                # digits only; higher terms contribute a multiple of B
                assert (r**k // (B * B)) % 10**10 == \
                    (F * c + H * a * a + (F * a) // B) % 10**10
                # first block of r^k and of k r + b (b<=122 arbitrary)
                assert (r**k // B) % B == (F * a) % B
                for b in [0, 122]:
                    assert ((k * r + b) // B) % B == (k * a) % B
                    assert (k * r + b) // (B * B) == k * c + (k * a) // B
    # 14r+122<U and r>=10^12 from q>=1/100, N=26,27 extremes
    for N in [26, 27, 28, 100]:
        rmax = isqrt(27 * 10**(2 * (N // 2)) // 20)
        assert 14 * rmax + 122 < 10**N
    print("boundary tests PASS")


if __name__ == '__main__':
    V = check_thresholds()
    assert len(V) == 610
    check_large(V)
    check_special()
    check_finite()
    boundary_tests()
    print("ALL INDEPENDENT CHECKS PASS")
