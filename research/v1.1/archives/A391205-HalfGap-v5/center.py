K=range(1,15);F=[k*2**(k-1) for k in K];G=[0]+[k*(k-1)//2*2**(k-2) for k in range(2,15)]
for side in range(4):
 b=[max(0,(g*275**2-int(k in (9,10) and (side>>(k-9))&1))//36) for k,g in zip(K,G)]
 A=[0]
 for j in range(45):
  m=10**j
  A=[z for t in A for i in range(int(j==0),10) for z in [t+m*i] if all(z**k//m%10!=7 and (f*z+x)//m%10!=7 for k,f,x in zip(K,F,b))]
  print(side,j+1,len(A),A[:3])
  if not A or len(A)>10000:break
 assert not A
