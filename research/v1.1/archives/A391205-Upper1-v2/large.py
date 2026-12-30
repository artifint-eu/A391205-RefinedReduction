K=range(1,15)
def step(t,d):
 a=tuple(x+k*d for k,x in zip(K,t))
 if all(v%10!=7 for v in a):return tuple(v//10 for v in a)
def closure(t):
 S=[t]
 for v in S:
  for d in range(10):
   u=step(v,d)
   if u and u not in S:S.append(u)
 return S
from fractions import Fraction as R
G=[k*(k-1)//2 for k in K]
def vectors(limit):
 c=[0]*14
 yield R(0),tuple(c)
 for q,k in sorted([(R(i,g),k) for k,g in enumerate(G) if g for i in range(1,int(limit*g)+1)],key=lambda p:(p[0],-p[1])):
  c[k]+=1
  yield q,tuple(c)
from functools import lru_cache
from math import isqrt
@lru_cache(None)
def prefixes(t):
 T=closure(t)
 return [a for a in range(1000,10000) if any(all('7' not in str(a*k+b) for k,b in zip(K,s)) for s in T)]
def compatible(a,l,h):
 for e in range(6,11):
  cap=R(27,200) if e%2 else R(27,20)
  if max(l,R(a*a,10**e))<=min(h,cap,R((a+1)**2,10**e)):return True
 return False
def suffix(c,l,h):
 A=[0]
 for j in range(26):
  m=10**j
  A=[a for p in A for d in range(int(j==0),10) for a in [p+d*m] if (j<9 or a%10**10!=2) and all((k*a+b)//m%10!=7 and a**k//m%10!=7 for k,b in zip(K,c))]
  if not A:return j+1
  if j==2 and l>=R(1,100):
   A=[a for a in A if any(compatible(p,l,h) for p in prefixes(tuple((k*a+b)//1000 for k,b in zip(K,c))))]
  if len(A)>500:break
 raise ArithmeticError(l,h,j,len(A),A[:4])
V=list(vectors(R(27,20)))
for i,(q,c) in enumerate(V):
 h=V[i+1][0] if i+1<len(V) else R(27,20)
 suffix(c,q-R(1,10**8),h)
print('done',len(V),prefixes.cache_info())
