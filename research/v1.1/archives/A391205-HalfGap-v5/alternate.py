"""Alternative sign certificate using comparison of reciprocal monomials."""
if not __debug__:raise SystemExit("Enable assertions")
import certify
from late import pair,U,O,late
def compare(p,strict):
 assert all(max(i)<=0 for i in p)
 # Positive terms can pay for negative terms smaller in both exponents.
 credit={i:c for i,c in p.items() if c>0}
 for i in sorted((i for i in p if p[i]<0),reverse=True):
  amount=-p[i]
  for j in sorted(credit):
   if j[0]>=i[0] and j[1]>=i[1]:
    paid=min(amount,credit[j])
    credit[j]-=paid
    amount-=paid
  if amount:return False
 return not strict or any(credit.values())
certify.positive=compare
assert certify.run()==pair(U,O,45,9)
late()
print('PASS alternate')
