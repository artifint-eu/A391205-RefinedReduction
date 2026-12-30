from frontier import *
S=[(0,)*14]
for s in S:
 for i in range(10):
  if all((t+i*k)%10!=7 for t,k in zip(s,K)):
   u=tuple((t+i*k)//10 for t,k in zip(s,K))
   if u not in S:S.append(u)
def filt(t):
 V=[0]
 for j in range(12):
  m=10**j
  V=[v for u in V for i in range(int(j==0),10) for v in [u+i*m] if (j<4 or v%100000!=2) and all(k*v//m%10!=7 and (g*v*v+x)//m%10!=7 for k,g,x in zip(K,G,t))]
  if not V:break
 return V
