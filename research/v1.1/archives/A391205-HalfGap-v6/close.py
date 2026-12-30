from sym import K,params
from small import hit
import ast
def lift(u,b,h,z0,n):
 F,G=params(u)
 A=[0]
 for j in range(n):
  m=10**j
  A=[z for t in A for i in range(int(j==0),10) for z in [t+m*i] if (j!=h-1 or z%10**h!=z0) and all((f*z+x)//m%10!=7 and z**k//m%10!=7 for k,f,x in zip(K,F,b))]
  if not A:break
 print('lift',u,b[-1],h,z0,j+1,len(A),flush=True)
 assert not A
def layers():
 for r in open('layer.log'):
  if r.startswith('remaining'):
   _,u,c,A=r.split(" ",3);yield int(u),int(c),ast.literal_eval(A)
def main():
 B=10**14
 assert [(u,c,len(A)) for u,c,A in layers()]==[(1,10,172),(1,1,286),(2,10,55),(2,1,1)]
 for u,c,A in layers():
  if (u,c)==(2,1):continue
  p=20 if u==1 else 13
  F,G=params(u)
  if u==1:
   assert 70*B//3 in A
   A.remove(70*B//3)
   if 50*B-1 in A:
    A.remove(50*B-1)
    assert c==1
    lift(1,[max(0,g*2500-1) for g in G],0,0,10)
    for a in range(1,10001):
     if a%10:assert any("7" in str(pow(-a,k,10**24)) or all("7" in str((2500*g-i-k*a)%10**24) for i in [0,1]) for k,g in zip(K,G))
   for z in range(-10000,0):
    if z%3==2:
     m=10**22;v=z*pow(3,-1,m)%m
     assert any('7' in str(pow(v,k,m)) for k in K)
   C=[a for a in A if 2000166600116599<=a<=2000166600116655]
   A=[a for a in A if a not in C]
   Q=B
   for j in range(15,24):
    Q*=10
    C=[a for v in C for i in range(10) for a in [10*v+i] if all(not hit(f*a,f*(a+1)+1,10**30*Q) and not hit(g*a*a//Q,g*(a+1)**2//Q+1,c*Q) for f,g in zip(F,G))]
   assert not C
  assert min(A)==p*B-1
  A.remove(p*B-1)
  b=[max(0,(g*p*p-1)//c) for g in G]
  lift(u,b,0,0,10)
  for a in range(1,1001):
   if a%10:
    assert any('7' in str(pow(-a,k,10**24)) or all('7' in str((z-f*a)%10**24) for z in [x,g*p*p//c]) for k,f,x,g in zip(K,F,b,G))
  groups={}
  for a in A:
   b=tuple(g*a*a//(B*B*c) for g in G)
   assert b==tuple((g*(a+1)**2+B)//(B*B*c) for g in G)
   groups.setdefault(b,[]).append(a)
  for b,Z in groups.items():
   lo=min(Z);hi=max(Z)+1
   print('band',u,c,lo,hi,flush=True)
   if u==2:
    assert 13*B<=lo<hi<=1300000020020834
    lift(u,b,10,2,46)
   elif hi<=20*B+167*10**8:
    lift(u,b,8,2,17)
   elif 2000199999999999<=lo<hi<=2000202010000000:
    assert c==1
    lift(1,b,13,2,32)
   else:
    assert c==1 and 2001999999999999<=lo<hi<=2002000100000000
    assert min(b[1:])>=14 and max(b)<10**5
    lift(1,b,5,99999,30)
    assert not any(all('7' not in str((k*z-(k==1))%1000) and '7' not in str(((-1)**(k-1)*k*z-k%2)%1000) for k in K) for z in range(1000) if z%10)
 print('PASS')
if __name__=='__main__':main()
