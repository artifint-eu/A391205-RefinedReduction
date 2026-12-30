"""Exact certificate for T <= r < 2T, U=cT², c=1 or 10, T=10^m, U>=10."""
from math import comb
K=range(1,15)
S={(7,6):(-70,-64,-46,-40,-34,-22,-16,-10,-4),(2,1):(-1,)}
def seven(lo,hi,limit):
    # A common decimal prefix forces 7 in a position of weight < limit.
    assert 0<=lo<=hi
    while limit>1:
        if lo==hi and lo%10==7:return True
        lo//=10;hi//=10;limit//=10
    return False

def possible(a,B):
    for k in K:
        G=comb(k,2)
        if seven(k*a,k*(a+1)+1,100*B):return False
        if seven(G*a*a//B,G*(a+1)**2//B+1,B):return False
    return True

def start():
    A=[1]
    for j in range(1,11):
        B=10**j
        A=[10*a+i for a in A for i in range(10) if possible(10*a+i,B)]
        print('level',j,len(A))
    assert set(A)=={(p*B+z)//d for (p,d),Z in S.items() for z in Z}
    assert all((p*B+z)%d==0 for (p,d),Z in S.items() for z in Z)

def invariant():
    B=10**11
    W=10**4
    for (p,d),Z in S.items():
        assert (9*B)%(d*d*W)==0
        def keep(z):
            assert (p*B+z)%d==0
            a=(p*B+z)//d
            for k in K:
                G=comb(k,2)
                lo=k*a;hi=k*(a+1)+1
                if seven(lo,hi,W):return False
                # Leading digits at and above B, constant for any larger B.
                assert max(abs(k*z),abs(k*(z+d)+d))<B
                if seven(lo//B,hi//B,100):return False
                lo=G*(p*p*B+2*p*z)//(d*d)
                hi=(G*(p*p*B+2*p*(z+d))*B+G*(z+d)**2)//(d*d*B)+1
                if seven(lo,hi,W):return False
            return True
        children=[10*z+d*i for z in Z for i in range(10) if keep(10*z+d*i)]
        print('induction',p,d,children)
        assert tuple(children)==Z

def terminal():
    T=10**16;M=10**15
    for (p,d),Z in S.items():
        assert 9*T%(d*M)==0
        for c in (1,10):
            A=[(p*T+z*10000)//d+i for z in Z for i in range(10000)]
            counts=[len(A)]
            assert all(abs(p*T-d*r)<=700000 for r in A)
            for k in K:
                num=comb(k,2)*p*p;den=c*d*d
                def valid(r):
                    if '7' in str(pow(r,k,M)):return False
                    upper=num//den
                    lower=max(0,(num-1)//den)
                    if p==2 and k>=2 and c*(2*T-r)>=10:upper=lower
                    return any('7' not in str((k*r+b)%M) for b in range(lower,upper+1))
                A=[r for r in A if valid(r)]
                counts.append(len(A))
            print('tail',p,d,c,counts)
            assert not A

def small(m,c):
    T=10**m;U=c*T*T
    if U==1:return
    A=[1]
    for j in range(1,m+1):
        B=10**j
        def keep(a):
            # exact monotone endpoints for both windows
            lo=a*(T//B);hi=(a+1)*(T//B)-1
            for k in K:
                V=U**(k-1)
                L=(U+lo)**k-V*(U+k*lo);H=(U+hi)**k-V*(U+k*hi)
                if seven(k*a+L*B//(V*T),k*hi*B//T+H*B//(V*T)+1,c*T*B):return False
                if seven(L*c*B//V,H*c*B//V,c*B):return False
            return True
        A=[10*a+i for a in A for i in range(10) if keep(10*a+i)]
    for r in A:assert any('7' in str((U+r)**k) for k in K),(m,c,r)
    print('small',m,c,len(A))

if __name__=='__main__':
    assert __debug__
    start();invariant();terminal()
    for m in range(16):
        for c in (1,10):small(m,c)
    print('PASS')
