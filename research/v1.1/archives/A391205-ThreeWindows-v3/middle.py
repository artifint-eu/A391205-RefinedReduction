"""Third window. N=2m+1, T=10^m, m>=26, r=2T+a, 0<a^2<=100T, 10 does not divide a."""
from fractions import Fraction as R
from math import comb
from upper1v3 import K
G=[comb(k,2) for k in K];H=[comb(k,3) for k in K]
def automaton():
    M=list(K)+[4*g for g in G]
    zero=(0,)*28
    S=[zero];edges=[]
    for s in S:
        for i in range(10):
            if all((t+i*f)%10!=7 for t,f in zip(s,M)):
                w=tuple((t+i*f)//10 for t,f in zip(s,M))
                assert (w!=zero or (s==zero and i==0))
                if w not in S:S.append(w)
                edges.append((S.index(s),i,S.index(w)))
    assert len(S)==12
    print('automaton',len(S),edges)

def negative():
    A=[0]
    for j in range(3):
        m=10**j
        A=[a for v in A for i in range(int(j==0),10) for a in [v+m*i]
           if all((k*a-int(2*g//5<k))//m%10!=7 and
                  ((-1)**(k-1)*k*a-k%2)//m%10!=7 for k,g in zip(K,G))]
        print('negative',j+1,A)
    assert not A

def check(v):
    A=[0]
    for j in range(16):
        m=10**j
        A=[a for r in A for i in range(int(j==0),10) for a in [r+i*m]
           if (j<2 or a%1000!=999) and (j<4 or a%100000!=1)
           and all((k*a+g*2//5)//m%10!=7 and a**k//m%10!=7 and
                   (4*g*a+b)//m%10!=7 for k,g,b in zip(K,G,v))]
        if not A:return j+1
    raise ArithmeticError((v,A[:5]))

if __name__=='__main__':
    assert __debug__
    automaton();negative()
    v=[4*h//5 for h in H]
    assert any('7' in str(4*g+b) for g,b in zip(G,v))
    events=sorted((R(5*i-4*h,5*g),-k) for k,(g,h) in enumerate(zip(G,H)) if g
                  for i in range(4*h//5+1,4*h//5+100*g+1))
    depth=check(v)
    for t,neg in events:
        v[-neg]+=1
        depth=max(depth,check(v))
    print('vectors',len(events)+1,'max depth',depth,'last',events[-1][0])
    print('PASS')
