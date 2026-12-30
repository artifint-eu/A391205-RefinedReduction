from joint import *
from census import S,filt
from linear import steps,M
Q=10**8
zero=(0,)*28
def finite():
 assert len(S)==12
 for s in S:assert not filt(s)
 states=[zero]
 for s in states:
  for i,t in steps(s):
   assert t!=zero or (s==zero and i==0)
   if t not in states:states.append(t)
 assert len(states)==12
 for a in (20202,60202):
  for s in states[1:]:
   V=[0]
   for j in range(5):
    m=10**j
    V=[v for b in V for i in range(10) for v in [b+i*m] if all((k*v+s[k-1])//m%10!=7 and (g*(4*v+a*a)+s[k+13])//m%10!=7 for k,g in zip(K,G))]
   assert not V
 print("suffix families",len(S),"carry states",len(states))
def records():
 # State after l digits. Retain the first six units, eight leading places
 # (zero padded on the right), and the simultaneous carries.
 A={(zero,0,0)}
 for j in range(1,30):
  A={(t,b+(i*10**(j-1) if j<=6 else 0),i*(Q//10)+p//10)
     for s,b,p in A for i,t in steps(s) if j>1 or i}
  if j==5:assert {b for s,b,p in A}=={20202,60202}
  yield j,A
  if j==10:prev=A
  if j==12:
   assert prev==A
   return
def bad(a,b):
 return any(a//m==b//m and a//m%10==7 for m in (1,10))
def finish(s,b,p,n,f):
 V=[0]
 for j in range(n):
  m=10**j
  V=[v for u in V for i in range(10) for v in [u+i*m] if all(
    (k*v+s[k-1])//m%10!=7 and (n==1 or
    (4*g*v+s[k+13]+f*g*b*b+2*k*10**(n-2))//m%10!=7)
    for k,g in zip(K,G))]
 for v in V:
  den=Q*10**n
  x=400*(p+Q*v)+100*Q*f*b*b
  y=x+400+10**n
  assert any(bad((g*x+2*k*den)//den,(g*y+2*k*den)//den) or
     bad(4*g+(5*g*x+4*h*den)//(5*den) ,4*g+(500*g*y+(400*h+55)*den)//(500*den))
     for k,g,h in zip(K,G,HH)),(s,b,p,n,f,v)
def certify():
 finite()
 for j,A in records():
  print("records",j,len(A))
  for s,b,p in A:
   finish(s,b,p,2,0)
   if j>=10:
    finish(s,b,p,2,10)
    for n in range(2,7):finish(s,b,p,n,1)
 finish(zero,0,0,1,0)
 finish(zero,0,0,2,0)
