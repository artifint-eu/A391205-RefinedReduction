from frontier import K,G
from math import comb
def low():
 A=[0]
 for j in range(1,26):
  M=10**j
  A=[v for a in A for i in range(int(j==1),10) for v in [a+i*(M//10)]
     if not(j>=3 and v%1000==999) and not(j>=5 and v%100000==1)
     and all(pow(v,k,M)//(M//10)!=7 and (k*v+k*(k-1)//5)//(M//10)%10!=7 for k in K)]
  print('suffix',j,len(A))
 assert not A
 assert not any(all('7' not in str((((-1)**(k-1))*k*z-k%2)%1000)
      and '7' not in str((k*z-(k*(k-1)//5<k))%1000) for k in K)
      for z in range(1000) if z%10)
 print('a=1',[(k,4*g+4*comb(k,3)//5) for k,g in zip(K,G) if '7' in str(4*g+4*comb(k,3)//5)])
 assert any('7' in str(4*g+4*comb(k,3)//5) for k,g in zip(K,G))
 M=list(K)+[4*g for g in G]
 zero=(0,)*len(M)
 Q=[zero]
 for state in Q:
  for i in range(10):
   v=[x+i*m for x,m in zip(state,M)]
   if any(x%10==7 for x in v):continue
   child=tuple(x//10 for x in v)
   assert child!=zero or (state==zero and i==0)
   if child not in Q:Q.append(child)
 print('carry',len(Q))
 assert len(Q)==12
if __name__=='__main__':low()
