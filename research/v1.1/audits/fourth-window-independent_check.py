"""Independent audit check for FourthWindow-v4, written from README spec.
Different structure from original: explicit BFS, digit predicates via %,
interval seven-detection via common quotient, records via dict sets."""
from fractions import Fraction as Fr
from math import comb
import sys

K = list(range(1, 15))
G = [k*(k-1)//2 for k in K]
C3 = [comb(k, 3) for k in K]
M28 = K + [4*g for g in G]

def digit7(x, j):
    return (x // 10**j) % 10 == 7

def clean(x):
    return '7' not in str(x)

def interval_forced7(lo, hi):
    """True if some decimal position is 7 for every integer in [lo,hi]."""
    p = 1
    while p <= hi:
        if lo // p == hi // p and (lo // p) % 10 == 7:
            return True
        p *= 10
    return False

# ---------- formula spot checks (1),(2),E bound,H<0 ----------
def formula_checks():
    import random
    rng = random.Random(20261230)
    for _ in range(300):
        D = rng.randint(12, 20); e = rng.randint(51, 70)
        m = D + e; H = e - D
        B = 10**D; S = 10**e; T = 10**m
        w = rng.randrange(1, min(S//20, 10**8)) | 1
        if w % 10 == 0: w += 1
        a = 1 + B*w
        if a >= 167*T//10**6: continue
        r = 2*T + a; N = 2*m + 1; U = 10**N; n = U + r
        W = 2*S + w
        assert n == 1 + B*W + 10*B*B*S*S
        x = Fr(r, T)
        for k, g, c in zip(K, G, C3):
            bk = (n**k)//U**(k-1) - U - k*r if k >= 2 else 0
            if k >= 2:
                assert bk == (2*g)//5, (k, bk)
            # L formula
            if k == 1:
                L = 0
            else:
                L = ((n**k)//10**((k-1)*N - m - 1)) % T
                R = Fr(c)*x**3/10 + sum(Fr(comb(k, i))*x**i/(10**(i-2)*T**(i-3)) for i in range(4, k+1))
                assert L == 4*g*a + int(g*Fr(a*a, T) + R), (k, L)
                E = R + Fr(2*g*w, S) + Fr(g, T)
                assert 0 <= E - Fr(4*c, 5) < Fr(11, 100), (k, float(E))
                if H >= 0:
                    P = 10**H
                    assert L == 4*g*B*w + 4*g + int(g*Fr(w*w, P) + E)
                    # block (1): digits [2D,3D) of n^k
                    blk = (n**k)//B**2 % B
                    assert blk == (g*w*w + 2*k*10**H + (k*w)//B) % B, (k, blk)
                    # (2): L mod B
                    assert L % B == (4*g + int(g*Fr(w*w, P) + E)) % B
    print("formula checks ok")

# ---------- census automaton ----------
def closure(mults, start=None):
    start = start or tuple([0]*len(mults))
    seen = {start}; frontier = [start]
    while frontier:
        nxt = []
        for s in frontier:
            for d in range(10):
                if all((s[i] + d*mults[i]) % 10 != 7 for i in range(len(mults))):
                    t = tuple((s[i] + d*mults[i])//10 for i in range(len(mults)))
                    if t not in seen:
                        seen.add(t); nxt.append(t)
        frontier = nxt
    return seen

S12 = closure(K)
assert len(S12) == 12
# only zero->zero edge into zero for 28-form automaton
ST28 = closure(M28)
assert len(ST28) == 12
for s in ST28:
    for d in range(10):
        if all((s[i] + d*M28[i]) % 10 != 7 for i in range(28)):
            t = tuple((s[i] + d*M28[i])//10 for i in range(28))
            assert t != (0,)*28 or (s == (0,)*28 and d == 0)
print("census 12 28states 12")

def suffix_alive(t, depth, forbid2=False):
    """Residues v mod 10^depth, units nonzero, kw and Gw^2+t_k clean per digit."""
    cur = [0]
    for j in range(depth):
        m = 10**j
        cur = [v + d*m for v in cur for d in range(1 if j == 0 else 0, 10)
               if not (forbid2 and j >= 4 and (v + d*m) % 100000 == 2)
               and all(not digit7(k*(v+d*m), j) and not digit7(g*(v+d*m)**2 + tt, j)
                       for k, g, tt in zip(K, G, t))]
        if not cur or len(cur) > 100:
            break
    return cur

# z<1: filt for each census state
for s in S12:
    assert not suffix_alive(s, 12, forbid2=True)
print("z<1 filt empty")

# first five digits of u in 28-form suffix
def suffix28(s, depth):
    cur = [0]
    for j in range(depth):
        m = 10**j
        cur = [v + d*m for v in cur for d in range(1 if j == 0 else 0, 10)
               if all(not digit7(M28[i]*(v+d*m) + s[i], j) for i in range(28))]
        if not cur: break
    return cur
assert sorted(suffix28((0,)*28, 5)) == [20202, 60202]
for a in (20202, 60202):
    for s in ST28:
        if s == (0,)*28: continue
        cur = [0]
        for j in range(5):
            m = 10**j
            cur = [v + d*m for v in cur for d in range(10)
                   if all(not digit7(k*(v+d*m) + s[k-1], j) and
                          not digit7(g*(4*(v+d*m) + a*a) + s[k+13], j)
                          for k, g in zip(K, G))]
        assert not cur
print("28-form five digits ok")

# records period two
def records():
    Q = 10**8
    cur = {((0,)*28, 0, 0)}; out = {}
    for j in range(1, 13):
        new = set()
        for s, b, p in cur:
            for d in range(1 if j == 1 else 0, 10):
                if all((s[i] + d*M28[i]) % 10 != 7 for i in range(28)):
                    t = tuple((s[i] + d*M28[i])//10 for i in range(28))
                    new.add((t, b + (d*10**(j-1) if j <= 6 else 0), d*(Q//10) + p//10))
        cur = new; out[j] = cur
        print("records", j, len(cur))
    assert out[10] == out[12]
    assert {b for s, b, p in out[5]} == {20202, 60202}
    return out

def bad2(lo, hi):
    return interval_forced7(lo, hi) and any(
        lo//p == hi//p and (lo//p) % 10 == 7 for p in (1, 10))

def finish(s, b, p, n, f):
    Q = 10**8
    cur = [0]
    for j in range(n):
        m = 10**j
        cur = [v + d*m for v in cur for d in range(10)
               if all(not digit7(k*(v+d*m) + s[k-1], j) and
                      (n == 1 or not digit7(4*g*(v+d*m) + s[k+13] + f*g*b*b + 2*k*10**(n-2), j))
                      for k, g in zip(K, G))]
    for v in cur:
        den = Q*10**n
        x = 400*(p + Q*v) + 100*Q*f*b*b
        y = x + 400 + 10**n
        assert any(bad2((g*x + 2*k*den)//den, (g*y + 2*k*den)//den) or
                   bad2(4*g + (5*g*x + 4*c*den)//(5*den),
                        4*g + (500*g*y + (400*c + 55)*den)//(500*den))
                   for k, g, c in zip(K, G, C3)), (s, b, p, n, f, v)

rec = records()
for j, A in rec.items():
    for s, b, p in A:
        finish(s, b, p, 2, 0)
        if j >= 10:
            finish(s, b, p, 2, 10)
            for n in range(2, 7):
                finish(s, b, p, n, 1)
finish((0,)*28, 0, 0, 1, 0)
finish((0,)*28, 0, 0, 2, 0)
print("tiny finish ok")

# ---------- section 4: q bound ----------
def gen_states(Q):
    out = set()
    for s in S12:
        lo = max(Fr(s[i], K[i]) for i in range(14))
        hi = min(Fr(s[i]+1, K[i]) for i in range(14))
        b = [int(4*lo*g) for g in G]
        out.add(s + tuple(b))
        events = sorted((Fr(i, g), -idx) for idx, g in enumerate(G) if g
                        for i in range(b[idx]+1, int((4*hi+Q)*g)+1))
        for _, negidx in events:
            b[-negidx] += 1
            out.add(s + tuple(b))
    return out

def steps28(s):
    return [tuple((s[i] + d*M28[i])//10 for i in range(28))
            for d in range(10)
            if all((s[i] + d*M28[i]) % 10 != 7 for i in range(28))]

def section4():
    A = gen_states(Fr(5, 2))
    for _ in range(2):
        A = {t for s in A for t in steps28(s)}
    # closure
    seen = set(A); frontier = list(A)
    while frontier:
        nxt = []
        for s in frontier:
            for t in steps28(s):
                if t not in seen:
                    seen.add(t); nxt.append(t)
        frontier = nxt
    good = {(0,)*28}
    while True:
        new = {s for s in seen if any(t in good for t in steps28(s))}
        if new == good: break
        good = new
    print(len(A), len(seen), len(good))
    assert (len(A), len(good)) == (179, 49)
    V = {(s, s[:14], 0) for s in A if s in good}
    for j in range(12):
        V = {(t, b, a + d*10**j) for s, b, a in V
             for d in range(10)
             if all((s[i] + d*M28[i]) % 10 != 7 for i in range(28))
             for t in [tuple((s[i] + d*M28[i])//10 for i in range(28))]
             if t in good}
    bad = []
    for s, b, a in V:
        t = tuple(k*a + x for k, x in zip(K, b))
        if suffix_alive(t, 12) and (a or s != (0,)*28):
            bad.append(a)
    print("positive integer part", len(bad))
    assert not bad

# ---------- prefix cells ----------
def prefix_cells(H):
    P = 10**H; A = [0]
    for j in range(H-3):
        b = 10**(H-4-j)
        def ok(a):
            if a*b*10**6 >= 167*P: return False
            for k, g in zip(K, G):
                if interval_forced7(k*a, k*(a+1)-1): return False
                if interval_forced7(4*g*a + g*a*a*b//P, 4*g*(a+1) + g*(a+1)**2*b//P + 1):
                    return False
            return True
        A = [10*a + i for a in A for i in range(10) if ok(10*a + i)]
    return A

def mid_ok(v, P, q):
    for g, c in zip(G, C3):
        lo = 4*g + (5*g*v*v + 4*c*P)//(5*P)
        hi = 4*g + (500*g*v*v + (400*c+55)*P)//(500*P)
        if lo//q % 10 == 7 and hi//q % 10 == 7:
            return False
    return True

def joint(H):
    depth = 51 - H; P = 10**H
    A = prefix_cells(H) if H >= 4 else [0]
    survivors = 0
    for a in A:
        for f in sorted({Fr(i, k) for k in K for i in range(k)}):
            if (a + f)*10**6 >= 167*P: continue
            t = tuple(k*(2*P + a) + int(k*f) for k in K)
            if any(not clean(x) for x in t): continue
            cur = [0]
            for j in range(depth):
                m = 10**j
                cur = [v + d*m for v in cur for d in range(1 if j == 0 else 0, 10)
                       if all(not digit7(k*(v+d*m), j) and
                              not digit7(g*(v+d*m)**2 + tt, j)
                              for k, g, tt in zip(K, G, t))
                       and (m < P or mid_ok(v + d*m, P, m//P))]
                if not cur: break
                assert len(cur) <= 200
            survivors += len(cur)
    print("small", H, len(A), survivors)
    assert survivors == 0

def bigH(H, depth=64):
    P = 10**H; A = prefix_cells(H); j = 0
    for j in range(1, depth+1):
        B = 10**j
        def ok(a):
            if a*10**6 >= 167*P*B or 1000*(a+1)**2 < 9*P*B*B: return False
            for k, g in zip(K, G):
                if interval_forced7(k*a, k*(a+1)-1): return False
                if interval_forced7(4*g*a + g*a*a//(P*B), 4*g*(a+1) + g*(a+1)**2//(P*B) + 1):
                    return False
            if j >= 4:
                for s in S12:
                    t = tuple(k*(2*P + a//B) + x for k, x in zip(K, s))
                    if any(t[i] - 2*K[i]*P < K[i]*a//B or
                           t[i] - 2*K[i]*P > (K[i]*(a+1)-1)//B for i in range(14)):
                        continue
                    if suffix_alive(t, min(max(j, 12, 51-H), depth)):
                        return True
                return False
            return True
        A = [10*a + i for a in A for i in range(10) if ok(10*a + i)]
        if not A: break
        if j >= max(12, 51-H):
            for a in A:
                t = tuple(2*k*P + k*a//B for k in K)
                if all(clean((g*a*a + x) % 10**j) or '7' not in str(g*a*a+x)[-j:]
                       for g, x in zip(G, t)):
                    T = P*B*B; n = 10*T*T + 2*T + 1 + B*a
                    assert any('7' in str(n**k) for k in K), (H, j, a)
    print("H", H, "depth", j, "left", len(A))
    assert not A

if __name__ == "__main__":
    formula_checks()
    section4()
    for h in range(25):
        joint(h)
    print("CORE PASS")
    if "--core" not in sys.argv:
        for h in range(25, 65):
            bigH(h)
        print("FULL PASS")
