from large import V,R,G,K,closure,prefixes
from math import comb
limit=R(27,20)
eps=R(1,10**8)
assert 2**14*limit*R(12,10**14)<eps
events={R(i,g) for g in G if g for i in range(1,2*g+1)}
points=sorted({R(0),limit}|events)
assert min(y-x for x,y in zip(points,points[1:]))>eps
W=[(R(0),(0,)*14)]
for x in sorted(events):
 if x>limit:break
 J=[k for k in range(2,15) if (x*comb(k,2)).denominator==1]
 for k in reversed(J):
  W.append((x,tuple(int(x*g)-int(j in J and j<k) for j,g in zip(K,G))))
assert V==W
for j in range(2,14):
 for d in range(3,15):
  assert R(comb(j,d),comb(j,2))<=R(comb(j+1,d),comb(j+1,2))
print('thresholds',len(set(q for q,c in W)), 'vectors',len(W))
t=(0,)*14
assert len(closure(t))==12
assert not any(2100<=a<2400 for a in prefixes(t))
print('zero carry',len(closure(t)),len(prefixes(t)))
