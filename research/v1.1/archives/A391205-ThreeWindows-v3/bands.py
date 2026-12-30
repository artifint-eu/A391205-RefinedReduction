"""Upper1, normalized r, 2 <= x < 10, h=0,1. g>=27."""
from upper1v3 import seven,K
from math import comb
from functools import lru_cache
G=tuple(comb(k,2) for k in K)
S={0:{(7,3):[-1],(3,1):[-1]},1:{(5,1):[-4,-3,-2,-1]}}

def extend(A,m,lo,hi,starts=None):
    assert all(0<=u-t<=1 for t,u in zip(lo,hi))
    for v in A:
        for i in range(int(m==1),10):
            a=v+i*m
            if starts and not any((a-s)%(10*m)<10**6 for s in starts):continue
            if all(a**k//m%10!=7 and ((k*a+t)//m%10!=7 or (k*a+u)//m%10!=7)
                   for k,t,u in zip(K,lo,hi)):yield a

@lru_cache(None)
def impossible(lo,hi):
    A=[0]
    for j in range(20):
        A=list(extend(A,10**j,lo,hi))
        if not A:return True
        if len(A)>100:return False
    return False

def run(h):
    A=list(range(2,10));c=10**h;counts=[]
    for j in range(15):
        B=10**j
        def keep(a):
            if h==1 and (a+1)*10**6<=2000167*B:return False
            for k,g in zip(K,G):
                if seven(k*a,k*(a+1)+1,1000*B):return False
                if seven(g*a*a//B,g*(a+1)**2//B+1,c*B):return False
            if j>=6:
                lo=tuple(g*a*a//(B*B*c) for g in G)
                hi=tuple((g*(a+1)**2+B)//(B*B*c) for g in G)
                if max(y-x for x,y in zip(lo,hi))<=1 and impossible(lo,hi):return False
            return True
        L=[a for a in A if keep(a)]
        counts.append(len(L))
        A=[10*a+i for a in L for i in range(10)]
    print('h',h,counts,L)
    assert set(L)=={(p*B+z)//d for (p,d),Z in S[h].items() for z in Z}

def stable(h,p,d,Z):
    c=10**h;B=10**15;W=10**9
    assert (9*B)%(d*d*W)==0
    def keep(z):
        assert (p*B+z)%d==0
        a=(p*B+z)//d
        for k,g in zip(K,G):
            if seven(k*a,k*(a+1)+1,W):return False
            assert max(abs(k*z),abs(k*(z+d)+d))<B
            if seven(k*a//B,(k*(a+1)+1)//B,1000):return False
            lo=g*(p*p*B+2*p*z)//(d*d)
            hi=(g*(p*p*B+2*p*(z+d))*B+g*(z+d)**2)//(d*d*B)+1
            if seven(lo,hi,W):return False
        return True
    children=[10*z+d*i for z in Z for i in range(10) if keep(10*z+d*i)]
    print('induction',p,d,children)
    assert children==Z
    Q=10**6;T=10**26
    assert 9*T%(d*10**22)==0
    starts=[(p*T+z*Q)//d for z in Z]
    lo=[max(0,(g*p*p-1)//(d*d*c)) for g in G];hi=[g*p*p//(d*d*c) for g in G]
    A=[0];counts=[]
    for j in range(22):
        A=list(extend(A,10**j,lo,hi,starts))
        counts.append(len(A))
    print('tail',p,d,counts)
    assert A==([] if d==3 else [10**22-1])

if __name__=='__main__':
    assert __debug__
    for h in (0,1):
        run(h)
        for (p,d),Z in S[h].items():stable(h,p,d,Z)
    print('PASS')
