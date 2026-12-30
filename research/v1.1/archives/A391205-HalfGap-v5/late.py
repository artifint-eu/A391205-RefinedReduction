from certify import *
def pair(E,F,t,s):
 return [add(mono(E,R(5,3)*10**t),mono(F,-R(c,600)*10**s),const(-R(b,600))) for c,b in [(3810,400),(3800,200)]]
def late():
 X=(2,1);Y=(3,2)
 A=pair(X,U,25,9)
 B=survivors(step(A),(Y,10**42),[O,U,X])
 print('cycle',len(B),show(B))
 assert B==pair(X,U,26,10)
 for a in B:assert rejected(a,(Y,10**42),[O,U,X],True)
 L=36
 A=pair((2,0),U,2*L-6,L-6)
 for h in range(-5,5):
  base=((3,0),10**(3*L+h))
  A=survivors(step(A),base,[O,U,(2,0)])
  print('late',h,len(A))
  if not A:break
  for a in A:
   assert rejected(a,base,[O,U,(2,0)],True)
 assert not A
if __name__=='__main__':late()
