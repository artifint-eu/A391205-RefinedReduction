if not __debug__:raise SystemExit('Enable assertions')
from finite import finite
from low import low
from late import run,pair,U,O,late
low()
finite()
assert run()==pair(U,O,45,9)
late()
print('PASS prefix')
