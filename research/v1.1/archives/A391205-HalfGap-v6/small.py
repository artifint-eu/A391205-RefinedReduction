def hit(a,b,m):
 while a and m>1:
  if a==b and a%10==7:return True
  a//=10;b//=10;m//=10
 return False
def small(u,c,d):
 T=10**d;U=c*T*T
 if 10*T>=U:return
 K=range(1,15);params=[(k,u**k*U,k*u**(k-1),U**(k-1)) for k in K]
 def ok(a,B):
  t=T//B;lo=a*t;hi=lo+t-1
  for k,n,f,v in params:
   L=(u*U+lo)**k-v*n
   H=(u*U+hi)**k-v*n
   if hit(L//(v*t),H//(v*t),c*T*B):return False
   if hit((L-f*lo*v)*c*B//v,(H-f*hi*v)*c*B//v,c*B):return False
  return True
 A=list(range(1,10));peak=0
 for j in range(d):
  B=10**j
  A=[10*a+i for a in A for i in range(10) if ok(10*a+i,B)]
  peak=max(peak,len(A))
  if not A:break
 for a in A:
  for i in range(10):
   r=10*a+i
   assert any('7' in str((u*U+r)**k) for k in K),(u,c,d,r)
 return (u,c,d,peak,len(A)*10)
def job(args):
 if not __debug__:raise RuntimeError('enable assertions')
 return small(*args)
if __name__=='__main__':
 from multiprocessing import Pool
 jobs=[(u,c,d) for u in range(1,10) for c in (1,10) for d in range(30 if u<=2 else 6) if c*10**d>10]
 with Pool(7) as workers:
  for row in workers.imap_unordered(job,jobs[::-1]):print(*row,flush=True)
