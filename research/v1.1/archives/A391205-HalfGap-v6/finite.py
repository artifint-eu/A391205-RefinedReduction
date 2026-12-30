from sym import params,K
from small import hit
def scan(u,l):
 F,G=params(u)
 M,C,D,e,h=(26,0,10,20,50) if u==2 else (40004,80004,10**6,14,100)
 A=[0]
 for t in range(3*l+25):
  Q=10**(l+t)
  def good(v):
   for f,g in zip(F,G):
    if hit(f*v,f*(v+1)-1,10**10*Q) or hit(C*g*Q+M*g*v+g*v*v//Q,C*g*Q+M*g*(v+1)+g*(v+1)**2//Q+1,Q*D):return False
   return True
  A=[v for a in A for i in range(int(t==0),10) for v in [10*a+i] if good(v)]
  if l+t>=e:
   for a in A:
    assert not all("7" not in str(f*a) and any("7" not in str((C*g*Q+M*g*a+x)%(D*Q)) for x in range(g*a*a//Q,(g*a*a*h+Q)//(h*Q)+1)) for f,g in zip(F,G))
  if not A:break
 assert not A
 print(u,l,t,flush=True)
def two(a,b):
 while a>0:
  if a==b and a%10==2:return True
  a//=10;b//=10
 return False
for v in range(1,100):
 assert any(two(f*v-1,f*(v+1) if v>=10 else f*v-1) or two(40004*g*v-2,40004*g*(v+1) if v>=10 else 40004*g*v) for f,g in zip(*params(1)))
for u in range(3,10):
 assert any(hit(u**k,((u*10**6+100)**k-1)//10**(6*k),10**20) for k in K)
for l in range(7,16):scan(2,l)
for l in range(2,40):scan(1,l)
print('PASS')
