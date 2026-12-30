"""Exact Laurent-polynomial certificate. Variables independently run over 1,10,100,..."""
from fractions import Fraction as R
from collections import Counter
from frontier import K,G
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
 while a:
  if a==b and a%10==7:
   for anchor in anchors:
    AA=shift(L,(-anchor[0],-anchor[1]));BB=shift(H,(-anchor[0],-anchor[1]))
    q=10**j
    # Positive-exponent parts must agree up to a common multiple of 10.
    if any((min(e)<0 or AA.get(e,0)!=BB.get(e,0) or (9*AA.get(e,0))%(10*q)) for e in set(AA)|set(BB) if max(e)>0):continue
    for e in list(AA):
     if max(e)>0:
      val=AA.pop(e);BB.pop(e);AA[O]=AA.get(O,0)+val;BB[O]=BB.get(O,0)+val
    if positive(add(AA,const(-q*a)),False) and positive(add(const(q*(a+1)),times(BB,-1)),True):return True
  a//=10;b//=10;j+=1
 return False
def rejected(A,base,anchors,terminal=False,linear=False):
 # base=(exponents,constant) gives 10^(l+t)
 U=A if terminal else add(A,const(1))
 for k in K:
  if digit(times(A,k),add(times(U,k),const(0 if terminal else -1)),anchors):return True
 def quad(P):
  if linear:return times(P,4)
  return add(times(P,4),times(shift(square(P),tuple(-i for i in base[0])),R(1,base[1])))
 L=quad(A);V=quad(U)
 for g in G[1:]:
  if digit(times(L,g),add(times(V,g),const(R(1,100) if terminal else 1)),anchors):return True
 return False
def step(A):return [add(times(a,10),const(i)) for a in A for i in range(10)]
def survivors(A,base,anchors,linear=False):
 return [a for a in A if not rejected(a,base,anchors,linear=linear)]
def show(A):return [int(value(a)) for a in A]
def first(t):
 A=list(range(1,10))
 from frontier import hit
 for j in range(t+1):
  A=[a for a in A if all(not hit(k*a,k*(a+1)-1) and not hit(4*g*a,4*g*(a+1)+1) for k,g in zip(K,G))]
  if j<t:A=[10*a+i for a in A for i in range(10)]
 return A
U=(1,0);V=(0,1);UV=(1,1);Y=(2,0)
def family(T,E):
 return [add(mono(E,p*R(T,6)),const(R(b,6))) for p,b in shapes]
shapes=[(7 if a<15*10**10 else 10,6*a-(7 if a<15*10**10 else 10)*10**11) for a in first(11)]
def run():
 L=36
 A=family(10**11,U)
 assert len(A)==15 and all((p*10**11+b)%6==0 for p,b in shapes)
 assert show(A)==first(11)
 B=survivors(step(A),None,[O,U],True)
 print('linear',len(B),show(B),flush=True)
 assert B==family(10**12,U)
 A=family(10**(L-5),U)
 for s in range(-4,10):
  base=(Y,10**(2*L+s))
  A=survivors(step(A),base,[O,U])
  print('transition',s,len(A),show(A)[:2],flush=True)
  if s>=-3:
   Z=[a for a in A if not rejected(a,base,[O,U],True)]
   print('terminal',s,len(Z),show(Z),flush=True)
   assert Z==([add(mono(U,R(5,3)*10**35),const(-R(2,3)))] if s==-1 else [])
 return A
if __name__=='__main__':run()
