from linear import *
def gen(Q):
 out=set()
 for s in S:
  lo=max(R(t,k) for k,t in zip(K,s));hi=min(R(t+1,k) for k,t in zip(K,s))
  b=[int(4*lo*g) for g in G]
  out.add(s+tuple(b))
  for y,i in sorted((R(i,g),-idx) for idx,g in enumerate(G) if g for i in range(b[idx]+1,int((4*hi+Q)*g)+1)):
   b[-i]+=1;out.add(s+tuple(b))
 return out
def go(starts):
 A=list(starts);seen=set(A)
 for s in A:
  for i,t in steps(s):
   if t not in seen:A.append(t);seen.add(t)
 good={(0,)*28}
 while True:
  B={s for s in A if any(t in good for i,t in steps(s))}
  if B==good:break
  good=B
 print(len(starts),len(A),len(good))
 V={(s,s[:14],0) for s in starts if s in good}
 for j in range(12):
  V={(t,b,a+i*10**j) for s,b,a in V for i,t in steps(s) if t in good}
  pass
  assert len(V)<100000
 C=[]
 for s,b,a in V:
  t=tuple(k*a+x for k,x in zip(K,b))
  if low(t,12) and (a or s!=(0,)*28):C.append((a,b[-1]))
 print("positive integer part",len(C))
 assert not C
def certify():
 A=gen(R(5,2))
 for _ in range(2):A={t for s in A for i,t in steps(s)}
 go(A)
