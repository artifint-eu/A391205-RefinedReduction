from upper1v3 import seven,K
from math import comb
F=[k*2**(k-1) for k in K]
def small(g,h):
    m=g-h;T=10**m;U=T*10**g;c=10**h
    V=[U**(k-1) for k in K]
    def keep(a,B):
        lo=a*(T//B);hi=(a+1)*(T//B)-1
        for k,f,v in zip(K,F,V):
            L=(2*U+lo)**k-v*(2**k*U+f*lo)
            H=(2*U+hi)**k-v*(2**k*U+f*hi)
            if seven(f*a+L*B//(v*T),(f*hi*v+H)*B//(v*T),10**g*B):return False
            if seven(L*c*B//v,H*c*B//v,c*B):return False
        return True
    A=list(range(1,10));counts=[]
    for j in range(m):
        B=10**j
        A=[10*a+i for a in A if keep(a,B) for i in range(10)]
        counts.append(len(A))
        if not A:break
    for r in A:
        assert any('7' in str((2*U+r)**k) for k in K),(g,h,r)
    print(g,h,max(counts or [9]),len(A),flush=True)
if __name__=='__main__':
    assert __debug__
    for g in range(1,23):
        for h in range(min(g,3)+1):small(g,h)
    print('PASS')
