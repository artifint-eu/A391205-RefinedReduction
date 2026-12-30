"""Independent audit checks for HalfGap-v5 lemma. Written from the
mathematical specification, not by copying the original scripts.
Exact integer / Fraction arithmetic only."""
from fractions import Fraction as Fr
from math import comb

K = list(range(1, 15))
G = [k*(k-1)//2 for k in K]
BETA = [2*g//5 for g in G]          # floor(2G/5)

def clean(x):
    return '7' not in str(x)

def common_seven(lo, hi):
    """True iff some decimal position is 7 for every integer in [lo,hi].
    Independent formulation: quotient intervals per position."""
    p = 1
    while p <= hi:
        if lo//p == hi//p and (lo//p) % 10 == 7:
            return True
        p *= 10
    return False

# --- 1. low suffix tree: a^k and k a + b_k clean in lower 25 digits,
#        excluding classes a=-1 mod 1000, a=1 mod 10^5 (handled separately)
def low_tree():
    cur = {0}
    counts = []
    for j in range(1, 26):
        mod = 10**j; place = 10**(j-1); nxt = set()
        for v in cur:
            for d in range(10):
                if j == 1 and d == 0: continue
                w = v + d*place
                if j >= 3 and w % 1000 == 999: continue
                if j >= 5 and w % 100000 == 1: continue
                if all((pow(w, k, mod)//place) != 7 and
                       ((k*w + BETA[k-1])//place) % 10 != 7 for k in K):
                    nxt.add(w)
        cur = nxt; counts.append(len(cur))
    return counts

# --- 2. class a = -1 + 10^J z, J>=3, 10 not | z: three-digit blocks
def minus_class():
    bad = []
    for z in range(1000):
        if z % 10 == 0: continue
        ok = True
        for k in K:
            e1 = (((-1)**(k-1))*k*z - (k % 2)) % 1000
            e2 = (k*z - (1 if BETA[k-1] < k else 0)) % 1000
            if not (clean(e1) and clean(e2)): ok = False; break
        if ok: bad.append(z)
    return bad

# --- 3. a = 1 terminal: L at k=4
def a_one():
    # R = H x^3/10 + tail, x=2+1/T, T>=10^26; show floor(R)=3 exactly
    # bounds with Fractions at T=10^26 (worst case), tail < 2^14*3^4/(100 T)
    T = 10**26; x = 2 + Fr(1, T)
    Rlo = 4*x**3/10
    Rhi = Rlo + Fr(2**14 * 3**4, 100*T)
    assert 3 < Rlo < Rhi < 4
    return 24 + 3

# --- 4. carry automaton for multipliers k and 4G: no return to zero
def carry():
    M = K + [4*g for g in G]
    zero = tuple([0]*len(M)); seen = {zero}; stack = [zero]; returns = []
    while stack:
        s = stack.pop()
        for d in range(10):
            v = [si + d*m for si, m in zip(s, M)]
            if any(x % 10 == 7 for x in v): continue
            child = tuple(x//10 for x in v)
            if child == zero and not (s == zero and d == 0):
                returns.append((s, d))
            if child not in seen:
                seen.add(child); stack.append(child)
    return len(seen), returns

# --- 5. prefix tree for finite ell=4..35, own interval derivation.
# Actual integers: floor(k w / 10^(e-j)) in [kA, k(A+1)-1];
# floor(F/10^(e-j)), F=4Gw+floor(Gq+eps), in integer parts of
# [G(4A+A^2/Q), G(4(A+1)+(A+1)^2/Q)+1]  (proved in audit text).
def interval_reject(A, Q):
    for k, g in zip(K, G):
        if common_seven(k*A, k*(A+1)-1): return True
        lo = 4*g*A + (g*A*A)//Q
        hi = 4*g*(A+1) + (g*(A+1)**2)//Q + 1
        if common_seven(lo, hi): return True
    return False

def terminal_survivors(A, Q):
    """Could A=w, Q=S be a terminal prefix? F=4GA+floor(G A^2/Q+eps),
    eps<1/100, so offset in [floor(GA^2/Q), floor(GA^2/Q+1/100)]."""
    for k, g in zip(K, G):
        if not clean(k*A): return False
        base = (g*A*A)//Q
        hi = (100*g*A*A + Q)//(100*Q)
        if not any(clean(4*g*A + x) for x in range(base, hi+1)):
            return False
    return True

def finite_ell(ell):
    A = list(range(1, 10)); term = []
    t = 0
    while A and t < 3*ell + 20:
        Q = 10**(ell+t)
        A = [a for a in A if 10**6*a < 167*Q and not interval_reject(a, Q)]
        if ell + t >= 21:   # terminal needs e=j>=21
            for a in A:
                if 100*a*a >= Q and terminal_survivors(a, Q):
                    term.append((t, a))
        A = [10*a+i for a in A for i in range(10)]
        t += 1
    return A, term, t

# --- 6. concrete-ell transition checks for ell>=36 induction shapes.
# Evaluate the claimed survivor forms at concrete ell and verify, with
# plain integer intervals, that exactly those children survive each step
# (for sampled ell), and terminal rejection except s=-1 special form.
def children_survivors(parents, Q):
    out = []
    for A in parents:
        for i in range(10):
            c = 10*A + i
            if not interval_reject(c, Q):
                out.append(c)
    return out

def shapes_at(t):
    # 15 forms (p*10^t+b)/6 from audit reconstruction of first(11) list;
    # recomputed here by running the linear-interval tree to t=11.
    A = list(range(1, 10))
    for tt in range(12):
        A = [a for a in A if all(
            not common_seven(k*a, k*(a+1)-1) and
            not common_seven(4*g*a, 4*g*(a+1)+1) for k, g in zip(K, G))]
        if tt < 11:
            A = [10*a+i for a in A for i in range(10)]
    return A

if __name__ == '__main__':
    print('low counts', low_tree())
    print('minus class survivors', minus_class())
    print('a=1 L(k=4)', a_one())
    print('carry states, returns', carry())
    for ell in range(4, 36):
        A, term, t = finite_ell(ell)
        assert not A, (ell, A)
        expect = [(ell-1, (5*10**(ell-1)-2)//3)] if ell >= 4 else []
        # terminal survivor may also appear if ell-1 level has j>=21 i.e. ell>=11;
        # for ell<11 terminal level j=2ell-1<21 cannot be terminal (e>=21)
        if 2*ell-1 >= 21:
            assert term == expect, (ell, term, expect)
        else:
            assert term == [], (ell, term)
        print('finite ell', ell, 'empty, terminal', term)
    base11 = shapes_at(11)
    print('linear t=11 survivors', len(base11), base11)
    print('PASS independent')

def pair_forms(ell, s):
    return [(5*10**(ell+s)//3) - (c*10**s + b)//600 if False else
            (1000*10**(ell+s) - (c*10**s + b))//600
            for c, b in [(3810, 400), (3800, 200)]]
    # (5/3)10^(ell+s) - (c 10^s+b)/600, exact integer

def concrete_induction(ell):
    base11 = shapes_at(11)
    shapes = [(7 if a < 15*10**10 else 10,
               6*a - (7 if a < 15*10**10 else 10)*10**11) for a in base11]
    A = [(p*10**(ell-5) + b)//6 for p, b in shapes]
    counts = []
    for s in range(-4, 10):
        Q = 10**(2*ell + s)
        A = children_survivors(A, Q)
        counts.append(len(A))
        if s >= -3:
            term = [a for a in A if terminal_survivors(a, Q)]
            expect = [(5*10**(ell-1)-2)//3] if s == -1 else []
            assert term == expect, (ell, s, term, expect)
    assert counts == [15,15,15,15,13,13,12,14,2,2,2,2,2,2], (ell, counts)
    assert sorted(A) == sorted(pair_forms(ell, 9)), ell
    print('concrete transitions ell', ell, counts)
    # late cycle s=10..ell-6
    A = pair_forms(ell, 9)
    for s in range(10, ell-5):
        Q = 10**(2*ell + s)
        A = children_survivors(A, Q)
        assert sorted(A) == sorted(pair_forms(ell, s)), (ell, s, A)
        assert not [a for a in A if terminal_survivors(a, Q)], (ell, s)
    print('concrete late ell', ell, 'to s', ell-6)
    # final h=-5..3, s=ell+h
    A = pair_forms(ell, ell-6)
    counts = []
    for h in range(-5, 4):
        s = ell + h; Q = 10**(2*ell + s)
        A = children_survivors(A, Q)
        counts.append(len(A))
        if A:
            assert not [a for a in A if terminal_survivors(a, Q)], (ell, h)
    assert counts == [2,2,2,2,2,1,1,1,0], (ell, counts)
    print('concrete final ell', ell, counts)

def linear_step():
    base11 = shapes_at(11)
    shapes = [(7 if a < 15*10**10 else 10,
               6*a - (7 if a < 15*10**10 else 10)*10**11) for a in base11]
    for t in range(11, 31):
        parents = [(pp*10**t + b)//6 for pp, b in shapes]
        surv = []
        for A in parents:
            for i in range(10):
                c = 10*A + i
                if all(not common_seven(k*c, k*(c+1)-1) and
                       not common_seven(4*g*c, 4*g*(c+1)+1)
                       for k, g in zip(K, G)):
                    surv.append(c)
        assert sorted(surv) == sorted((pp*10**(t+1)+b)//6 for pp, b in shapes)
    print('linear step t=11..30 closed, 15 forms')

if __name__ == '__main__':
    linear_step()
    for ell in (36, 40, 60):
        concrete_induction(ell)
    print('PASS concrete induction')
