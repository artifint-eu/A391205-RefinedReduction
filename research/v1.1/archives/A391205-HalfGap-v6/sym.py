"""Exact Laurent-polynomial certificate. X runs over powers of 10 for u=2 and of 10**8 for u=1. The second exponent is unused."""
from fractions import Fraction as R
from collections import Counter
O=(0,0)
def add(*args):
 z={}
 for p in args:
  for i,t in p.items():z[i]=z.get(i,0)+t
 return {i:t for i,t in z.items() if t}
def times(p,c):
 return {i:t*c for i,t in p.items() if t*c}
def shift(p,n):
 return {(i+n[0],j+n[1]):t for (i,j),t in p.items()}
def mono(exp,c):return {exp:R(c)} if c else {}
def const(c):return mono(O,c)
def square(p):
 return add(*(times(shift(p,i),t) for i,t in p.items()))
def value(p):return sum(p.values(),R(0))
def positive(p,strict):
 from math import comb
 if not p:return not strict
 m=min(i for i,j in p);n=min(j for i,j in p)
 z=Counter()
 for (i,j),c in p.items():
  for a in range(i-m+1):
   for b in range(j-n+1):z[a,b]+=c*comb(i-m,a)*comb(j-n,b)
 return min(z.values())>=0 and (not strict or z[O]>0)
def digit(L,H,anchors):
 # Test pairs of endpoints after dividing by a candidate decimal weight.
 # Only weights that are ordinary integer powers of ten for all parameters.
 a=value(L)//1;b=value(H)//1
 j=0
 while a>0:
  if a==b and a%10==7:
   for anchor in anchors:
    AA=shift(L,(-anchor[0],-anchor[1]));BB=shift(H,(-anchor[0],-anchor[1]))
    q=10**j
    # Positive-exponent parts must agree up to a common multiple of 10.
    if any((min(e)<0 or AA.get(e,0)!=BB.get(e,0) or (periodmod*AA.get(e,0))%(10*q)) for e in set(AA)|set(BB) if max(e)>0):continue
    for e in list(AA):
     if max(e)>0:
      val=AA.pop(e);BB.pop(e);AA[O]=AA.get(O,0)+val;BB[O]=BB.get(O,0)+val
    if positive(add(AA,const(-q*a)),False) and positive(add(const(q*(a+1)),times(BB,-1)),True):return True
  a//=10;b//=10;j+=1
 return False
def rejected(A,base,anchors,terminal=False,linear=False):
 # base=(exponents,constant) gives 10^(l+t)
 U=A if terminal else add(A,const(1))
 for k in F:
  if digit(times(A,k),add(times(U,k),const(0 if terminal else -1)),anchors):return True
 def quad(P):
  if linear:return times(P,M)
  return add(times(P,M),times(shift(square(P),tuple(-i for i in base[0])),R(1,base[1])))
 L=quad(A);V=quad(U)
 for g in G[1:]:
  if digit(times(L,g),add(times(V,g),const(R(1,50) if terminal and not linear else 1)),anchors):return True
 return False
def step(A):return [add(times(a,10),const(i)) for a in A for i in range(10)]
def survivors(A,base,anchors,linear=False):
 return [a for a in A if not rejected(a,base,anchors,linear=linear)]
def show(A):return [int(value(a)) for a in A]
from small import hit
K=range(1,15);O=(0,0);U=(1,0);Y=(2,0)
def params(u):
 return [k*u**(k-1) for k in K],[0]+[k*(k-1)//2*u**(k-2) for k in range(2,15)]
def run(u,L):
 global M,F,G,periodmod
 periodmod=9 if u==2 else 10**8-1
 F,G=params(u)
 M,period,cut,center,start=(26,1,8,R(961,480),8) if u==2 else (40004,8,5,R(166650000,99999999),17)
 A=[const(0)]
 D={}
 for t in range(start+period):
  A=survivors(step(A) if t else [const(i) for i in range(1,10)],None,[O],True)
  assert all(rejected(a,None,[O],True,True) for a in A),(t,show(A))
  if t>=start:D[t]=[value(a)-center*10**t for a in A]
 def fam(t):
  return [add(mono(U,center*10**t),const(b)) for b in D[start+(t-start)%period]]
 for t in range(start,start+period):
  A=fam(t)
  assert all(rejected(a,None,[O,U],True,True) for a in A),('term',t)
  assert survivors(step(A),None,[O,U],True)==fam(t+1),('step',t)
 print('cycle',u,[len(a) for a in D.values()],flush=True)
 for l in range(L,L+period):
  A=fam(l-cut)
  for s in range(1-cut,55):
   base=(Y,10**(2*l+s))
   A=survivors(step(A),base,[O,U])
   assert all(rejected(a,base,[O,U],True) for a in A),(l,s,show(A)[:2])
   if not A or len(A)>150:break
  print('end',l,s,len(A),flush=True)
  assert not A
if __name__=='__main__':
 run(2,16)
 run(1,40)
