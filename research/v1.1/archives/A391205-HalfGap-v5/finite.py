from frontier import *
def good(v,B):
 for k,g in zip(K,G):
  if hit(k*v,k*(v+1)-1):return False
  if hit(4*g*v+g*v*v//B,4*g*(v+1)+g*(v+1)**2//B+1):return False
 return True
def finite():
 for l in range(4,36):
  A=list(range(1,10))
  count=0
  for t in range(2*l+15):
   B=10**(l+t)
   A=[a for a in A if 10**6*a<167*B and good(a,B)]
   if not A:break
   if l+t>=21:
    for a in A:
     if a*a*100<B:continue
     count+=1
     if all('7' not in str(k*a) and any('7' not in str(4*g*a+x)
        for x in range(g*a*a//B,(g*a*a*100+B)//(100*B)+1)) for k,g in zip(K,G)):
      assert t==l-1 and 3*a==5*10**t-2
      assert 27*B<=100*a*a and 1000000*a*a+41*B<280000*B
   A=[10*a+i for a in A for i in range(10)]
  assert not A
  print('finite',l,'empty at',t,'terminal tests',count)
