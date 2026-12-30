"""Separate integer-only tree, no imports from the certificate.
At each level use the common initial decimal string instead of digit weights."""
if not __debug__:raise SystemExit("Enable assertions")
def forced(a,b):
 x,y=str(a),str(b)
 if len(x)!=len(y):return False
 for u,v in zip(x,y):
  if u!=v:return False
  if u=='7':return True
 return False

def run(l):
 A=[0]
 for t in range(2*l+15):
  q=10**(l+t)
  C=[]
  for p in A:
   for a in range(10*p,10*p+10):
    if not a or a*1000000>=167*q:continue
    for k in range(1,15):
     m=k*(k-1)//2
     if forced(k*a,k*a+k-1) or forced(m*a*(4*q+a)//q,m*(a+1)*(4*q+a+1)//q+1):break
    else:
     C.append(a)
     if l+t<21 or 100*a*a<q:continue
     for k in range(1,15):
      m=k*(k-1)//2
      d=m*a*(4*q+a)
      if '7' in str(k*a) or forced(d//q,(100*d+q)//(100*q)):break
     else:
      assert forced(100*a*a//q,(1000000*a*a+41*q)//(10000*q))
  A=C
  if not A:break
 assert not A
 print(l,t)
if __name__=='__main__':
 for l in [*range(4,51),60,80,100,150,200]:run(l)
 print('PASS cross')
