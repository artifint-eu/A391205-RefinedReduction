"""Large-g proof for n=2U+r, h>=0. Run small2.py as well."""
from functools import lru_cache
from math import comb
from upper1v3 import seven,K
F=tuple(k*2**(k-1) for k in K)
G=tuple(comb(k,2)*2**max(k-2,0) for k in K)
H=tuple(comb(k,3)*2**max(k-3,0) for k in K)
assert max(G)*100+1<10**9 and max(H)*1000+1<10**9

def extend(A,m,lo,hi,start=None):
    assert all(0<=u-t<=1 for t,u in zip(lo,hi))
    for v in A:
        for i in range(int(m==1),10):
            a=v+i*m
            if start is not None and (a-start)%(10*m)>=10**9:continue
            if all(a**k//m%10!=7 and ((f*a+t)//m%10!=7 or (f*a+u)//m%10!=7)
                   for k,f,t,u in zip(K,F,lo,hi)):
                yield a

@lru_cache(None)
def impossible(lo,hi):
    A=[0]
    for j in range(20):
        A=list(extend(A,10**j,lo,hi))
        if not A:return True
        if len(A)>100:return False # retain this interval, never prune on overflow
    return False

def run(h):
    A=list(range(1,10));c=10**h
    counts=[]
    for j in range(14):
        B=10**j
        def keep(a):
            for f,g in zip(F,G):
                if seven(f*a,f*(a+1)+1,10**6*B):return False
                if seven(g*a*a//B,g*(a+1)**2//B+1,c*B):return False
            if j>=6:
                lo=tuple(g*a*a//(B*B*c) for g in G)
                hi=tuple((g*(a+1)**2+B)//(B*B*c) for g in G)
                if max(y-x for x,y in zip(lo,hi))<=1 and impossible(lo,hi):return False
            return True
        S=[a for a in A if keep(a)]
        counts.append(len(S))
        if not S:break
        A=[10*a+i for a in S for i in range(10)]
    print('h',h,counts,S,flush=True)
    if h==0:assert S==[(55*10**13-4)//12] and j==13
    else:assert not S

def induction():
    B=10**14;W=10**9;p=55;d=12
    assert (9*B)%(d*d*W)==0
    def keep(z):
        assert (p*B+z)%d==0
        a=(p*B+z)//d
        for f,g in zip(F,G):
            if seven(f*a,f*(a+1)+1,W):return False
            assert max(abs(f*z),abs(f*(z+d)+d))<B
            if seven(f*a//B,(f*(a+1)+1)//B,10**6):return False
            lo=g*(p*p*B+2*p*z)//(d*d)
            hi=(g*(p*p*B+2*p*(z+d))*B+g*(z+d)**2)//(d*d*B)+1
            if seven(lo,hi,W):return False
        return True
    Z=[z for z in range(-40,80,12) if keep(z)]
    print('induction',Z)
    assert Z==[-4]

def terminal():
    p=55;d=12;Q=10**9;T=10**23
    assert 9*T%(d*10**19)==0
    start=(p*T-4*Q)//d
    lo=[max(0,(g*p*p-1)//(d*d)) for g in G];hi=[g*p*p//(d*d) for g in G]
    A=[0];counts=[]
    for j in range(19):
        A=list(extend(A,10**j,lo,hi,start))
        counts.append(len(A))
    print('terminal',counts)
    assert not A

if __name__=='__main__':
    assert __debug__
    for h in range(8):run(h)
    assert impossible((0,)*14,(0,)*14)
    induction();terminal()
    print('PASS')
