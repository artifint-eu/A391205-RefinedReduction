from frontier import *
from census import S
def run(H,depth=64):
 P=10**H; A=prefix(H)
 for j in range(1,depth+1):
  B=10**j
  def ok(a):
   if a*10**6>=167*P*B or 1000*(a+1)**2<9*P*B**2:return False
   for k,g in zip(K,G):
    if hit(k*a,k*(a+1)-1):return False
    if hit(4*g*a+g*a*a//(P*B),4*g*(a+1)+g*(a+1)**2//(P*B)+1):return False
   if j>=4:
    for s in S:
     t=tuple(k*(2*P+a//B)+x for k,x in zip(K,s))
     if any(x<k*a//B or x>(k*(a+1)-1)//B for k,x in zip(K,[val-2*k*P for k,val in zip(K,t)])):continue
     if low(t,min(max(j,12,51-H),depth)):return True
    return False
   return True
  A=[10*a+i for a in A for i in range(10) if ok(10*a+i)]
  if not A:break
  if j>=max(12,51-H):
   for a in A:
    t=tuple(2*k*P+k*a//B for k in K)
    if all('7' not in str(g*a*a+x)[-j:] for g,x in zip(G,t)):
     T=P*B*B;n=10*T*T+2*T+1+B*a
     assert any('7' in str(n**k) for k in K),(H,j,a)
 print('H',H,'depth',j,'left',len(A),flush=True)
 assert not A
if __name__=='__main__':
 for h in range(25,65):run(h)
