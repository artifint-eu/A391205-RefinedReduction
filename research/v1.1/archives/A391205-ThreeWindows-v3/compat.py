from slope import *
def closure(v):
 S=[tuple([0]*14+v)]
 for s in S:
  for i in range(10):
   if all((t+i*f)%10!=7 for t,f in zip(s,M)):
    w=tuple((t+i*f)//10 for t,f in zip(s,M))
    if w not in S:S.append(w)
 return S
def check(v,l,h):
 S=closure(v)
 for e in range(2,8):
  for p in range(100,1000):
   if h*10**e<p*p:break
   if (p+1)**2<l*10**e:continue
   for s in S:
    if all('7' not in str(f*p+t) for f,t in zip(M,s)):return p,e
if __name__=="__main__":
    assert __debug__
    v=[0]*14
    E=sorted((R(i,g),-k) for k,g in enumerate(G) if g for i in range(1,g+1))
    count=0
    for j,(t,k) in enumerate(E[:-1]):
        v[-k]+=1
        if t<R(1,9):continue
        if t>=R(25,91):break
        count+=1
        if accept(v)[0]:
            assert not check(v,t-R(1,10**7),E[j+1][0])
    assert t==R(25,91)
    print("additional excluded vectors",count)
    v[-k]+=1
    print("first inconclusive prefix",t,E[j+1][0],check(v,t-R(1,10**7),E[j+1][0]))
    print("PASS")
