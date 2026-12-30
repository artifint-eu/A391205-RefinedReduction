import os,sys,subprocess,hashlib,zipfile
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
os.chdir(Path(__file__).resolve().parent)
for row in Path('SHA256SUMS').read_text().splitlines():
 h,p=row.split('  ')
 assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
with zipfile.ZipFile('A391205-HalfGap-v5.zip') as z:
 assert z.read('layer.log')==Path('layer.log').read_bytes()
print('hashes PASS',flush=True)
for name in ['sym','finite','close','small']:
 if '--quick' in sys.argv and name in ('close','small'):continue
 output=subprocess.check_output([sys.executable,'-B',name+'.py']).decode().splitlines()
 expected=Path(name+'.log').read_text().splitlines()
 if name=='small':
  assert sorted(output)==sorted(expected) and len(output)==177
 else:assert output==expected
 print(name,'PASS',flush=True)
