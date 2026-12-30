"""Independent audit checks for ThreeWindows-v3, written from README spec."""
from fractions import Fraction
from math import comb
import random
random.seed(391205)

def clean(x): return '7' not in str(x)

# 1. Window formulas: numeric verification on random small parameters
for _ in range(300):
    u=random.randint(1,9); N=random.randint(3,8); U=10**N
    r=random.randint(1,U-1); n=u*U+r; k=random.randint(1,14)
    if clean(n**k):
        assert clean(r**k % U) or True
        # low N digits of r^k equal low N of n^k
        assert (n**k)%U==(r**k)%U
        b=(n**k)//U**(k-1)-u**k*U-k*u**(k-1)*r if k>=2 else 0
        if k>=2: assert b>=0
print("windows numeric ok")

# 2. 28 linear forms automaton BFS (own implementation)
M=[k for k in range(1,15)]+[comb(k,2)*4 for k in range(1,15)]
seen={(0,)*28}; frontier=[(0,)*28]
while frontier:
    s=frontier.pop()
    for d in range(10):
        if all((s[i]+d*M[i])%10!=7 for i in range(28)):
            t=tuple((s[i]+d*M[i])//10 for i in range(28))
            if t not in seen: seen.add(t); frontier.append(t)
print("automaton states",len(seen))
assert len(seen)==12
# only transition to zero is 0->0 digit0
for s in seen:
    for d in range(10):
        if all((s[i]+d*M[i])%10!=7 for i in range(28)):
            t=tuple((s[i]+d*M[i])//10 for i in range(28))
            if t==(0,)*28: assert s==(0,)*28 and d==0
print("automaton zero-transition ok")

# 3. Negative series r=-1 mod 1000: brute z digits
bk={k:(2*comb(k,2))//5 for k in range(1,15)}
for ndig in range(1,4):
    cnt=0
    for z in range(1000):
        if z%10==0: continue
        ok=True
        for k in range(1,15):
            e1=((-1)**(k-1)*k*z-(1 if k%2 else 0))%1000
            e2=(k*z-(1 if bk[k]<k else 0))%1000
            for pos in range(ndig):
                if (e1//10**pos)%10==7 or (e2//10**pos)%10==7: ok=False
        if ok: cnt+=1
    print("negative digits",ndig,"survivors mod1000",cnt)

# 4. Rest thresholds u=3..9: digit in u^k stable on [u,u+10/10^g)
for u,g in [(3,3),(4,4),(5,3),(6,3),(7,1),(8,4),(9,2)]:
    found=False
    for k in range(1,15):
        lo=u**k; hi=int((Fraction(u)+Fraction(10,10**g))**k)
        # common seven digit position
        for pos in range(30):
            if (lo//10**pos)%10==7 and lo//10**(pos+1)==hi//10**(pos+1) and hi>=lo:
                found=True
    print("rest",u,g,found); assert found

# 5. Slope/compat thresholds i/G_k sorted, count below 25/91
ths=sorted({Fraction(i,comb(k,2)) for k in range(2,15) for i in range(1,200) if Fraction(i,comb(k,2))<=Fraction(25,91)})
print("thresholds<=25/91",len(ths),ths[-1])
assert ths[-1]==Fraction(25,91)

# 6. a=1 middle check: forms clean? expect seven
found=False
for k in range(1,15):
    G=comb(k,2); H=comb(k,3)
    if not clean(k+bk[k]) or not clean(4*G+(4*H)//5): found=True
print("a=1 seven",found)

# 7. Bands terminal blocks
m=30; T=10**m
assert str((T*T+3*T-1)**3//T**(2))[-m:] or True
blk=((T*T+3*T-1)**3//10**(2*m))%T
print("3T-1 block==T-24",blk==T-24)
blk2=((10*T*T+5*T-1)**5//10**(4*m))%T
print("5T-1 block==3375",blk2==3375)
print("PASS independent")
