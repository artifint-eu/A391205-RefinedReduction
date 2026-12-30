import joint,states,tiny,bigH,sys
if not __debug__:raise SystemExit('Python assertions must be active')
tiny.certify()
states.certify()
for h in range(25):joint.run(h,51-h)
print('CORE PASS',flush=True)
if '--core' not in sys.argv:
 for h in range(25,65):bigH.run(h)
 print('FULL PASS')
