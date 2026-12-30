from math import isqrt
K=range(1,15)
for N in range(1,26):
 U=10**N
 L=isqrt(27*U//20 if N%2==0 else 27*U//200)
 def b(k,r):return (U+r)**k//U**(k-1)-U-k*r
 cuts={1,L+1}
 for k in K:
  for i in range(1,b(k,L)+1):
   lo,hi=0,L
   while hi-lo>1:
    mid=(hi+lo)//2
    if b(k,mid)>=i:hi=mid
    else:lo=mid
   cuts.add(hi)
 cuts=sorted(cuts)
 count=0
 for lo,hi in zip(cuts,cuts[1:]):
  c=[b(k,lo) for k in K]
  if c!=[b(k,hi-1) for k in K]:raise ArithmeticError(N,lo,hi)
  S=[0]
  m=1
  while m<hi and S:
   S=[v for p in S for d in range(int(m==1),10) for v in [p+d*m]
      if v<hi and v+((hi-1-v)//(10*m))*10*m>=lo and
      all((k*v+t)//m%10!=7 and v**k//m%10!=7 for k,t in zip(K,c))]
   m*=10
  for v in S:
   if not any('7' in str((U+v)**k) for k in K):raise ArithmeticError(N,v)
   count+=1
 print(N,L,len(cuts)-1,count,flush=True)
