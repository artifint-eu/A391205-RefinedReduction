def hit(a,b,M):
 while a and M>1:
  if a==b and a%10==7:return True
  a//=10;b//=10;M//=10
 return False
def test(u,c):
 K=range(1,15);F=[k*u**(k-1) for k in K];G=[0]+[k*(k-1)//2*u**(k-2) for k in range(2,15)]
 def ok(a,B):
  for f,g in zip(F,G):
   if hit(f*a,f*(a+1)+1,10**30*B) or hit(g*a*a//B,g*(a+1)**2//B+1,c*B):return False
  if B<10**6:return True
  b=[g*a*a//(B*B*c) for g in G];d=[(g*(a+1)**2+B)//(B*B*c) for g in G]
  if max(y-x for x,y in zip(b,d))>1:return True
  return flex(tuple(b),tuple(d))
 from functools import lru_cache
 @lru_cache(None)
 def flex(b,d):
  Z=[0]
  for j in range(20):
   m=10**j
   Z=[z for t in Z for i in range(int(j==0),10) for z in [t+m*i] if all(z**k//m%10!=7 and ((f*z+x)//m%10!=7 or (f*z+y)//m%10!=7) for k,f,x,y in zip(K,F,b,d))]
   if not Z:return False
   if len(Z)>100:break
  return True
 A=list(range(1,10))
 for j in range(15):
  B=10**j
  A=[10*a+i for a in A for i in range(10) if ok(10*a+i,B)]
  print(u,c,j,len(A),A[:4],flush=True)
  if not A:break
 print("remaining",u,c, A,flush=True)
for u in (1,2):
 for c in (10,1):test(u,c)
