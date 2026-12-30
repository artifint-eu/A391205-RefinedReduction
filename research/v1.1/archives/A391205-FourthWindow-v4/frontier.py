from fractions import Fraction as R
from functools import lru_cache
K=range(1,15);G=[k*(k-1)//2 for k in K]
def hit(a,b):
 while a:
  if a==b and a%10==7:return True
  a//=10;b//=10
 return False
@lru_cache(None)
def low(t,depth):
 A=[0]
 for j in range(depth):
  m=10**j
  A=[v for a in A for i in range(int(j==0),10) for v in [a+i*m] if all(k*v//m%10!=7 and (g*v*v+x)//m%10!=7 for k,g,x in zip(K,G,t))]
  if not A or len(A)>100:break
 return A
def prefix(H):
 P=10**H;A=[0]
 for j in range(H-3):
  B=10**(H-4-j)
  def ok(a):
   if a*B*10**6>=167*P:return False
   for k,g in zip(K,G):
    if hit(k*a,k*(a+1)-1):return False
    if hit(4*g*a+g*a*a*B//P,4*g*(a+1)+g*(a+1)**2*B//P+1):return False
   return True
  A=[10*a+i for a in A for i in range(10) if ok(10*a+i)]
 return A
