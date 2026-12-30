from frontier import *
from math import comb
HH=[comb(k,3) for k in K]
def mid(a,P,q):
 for g,h in zip(G,HH):
  L=4*g+(5*g*a*a+4*h*P)//(5*P)
  U=4*g+(500*g*a*a+(400*h+55)*P)//(500*P)
  if L//q%10==7 and U//q%10==7:return False
 return True
def run(H,depth):
 P=10**H;A=prefix(H) if H>=4 else [0];C=[]
 for a in A:
  for f in sorted({R(i,k) for k in K for i in range(k)}):
   if (a+f)*10**6>=167*P:continue
   t=tuple(k*(2*P+a)+int(k*f) for k in K)
   if any('7' in str(x) for x in t):continue
   V=[0]
   for j in range(depth):
    m=10**j
    V=[v for u in V for i in range(int(j==0),10) for v in [u+i*m] if all(k*v//m%10!=7 and (g*v*v+x)//m%10!=7 for k,g,x in zip(K,G,t)) and (m<P or mid(v,P,m//P))]
    if not V:break
    assert len(V)<=200
   if V:C.append((a,f,len(V),V[0]))
 print("small",H,len(A),len(C),flush=True)
 assert not C
