from pathlib import Path
import subprocess,sys,hashlib
root=Path(__file__).resolve().parent
for row in (root/'SHA256SUMS').read_text().splitlines():
 h,p=row.split('  ')
 if hashlib.sha256((root/p).read_bytes()).hexdigest()!=h:raise RuntimeError(p)
for script,log in [('check','prefix'),('alternate','alternate'),('cross','cross'),('layer','layer'),('center','center')]:
 result=subprocess.check_output([sys.executable,'-B',script+'.py'],cwd=root)
 if result.decode().splitlines()!=(root/(log+'.log')).read_text().splitlines():raise RuntimeError(script)
 print(script,'PASS',flush=True)
