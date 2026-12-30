"""Run from the extracted directory with Python 3.11+."""
from pathlib import Path
import sys, subprocess, hashlib, zipfile, tempfile
ROOT=Path(__file__).resolve().parent
MAIN="upper1v3 small1 bands upper2v2 small2 rest middle slope compat lift_fast gap".split()
EXTRA=["lifting","force"]
def run(folder,name):
    print('checking',name,flush=True)
    data=subprocess.run([sys.executable,'-E',name+'.py'],cwd=folder,check=True,stdout=subprocess.PIPE,text=True).stdout
    expected=(folder/(name+'.log')).read_text()
    if name=='audit':
        data=data.replace(data.splitlines()[0],data.splitlines()[0].split('CacheInfo')[0])
        expected=expected.replace(expected.splitlines()[0],expected.splitlines()[0].split('CacheInfo')[0])
    if data.splitlines()!=expected.splitlines():raise ArithmeticError(name)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ')
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:raise ArithmeticError(name)
    if '--quick' not in sys.argv:
        with tempfile.TemporaryDirectory() as temp:
            with zipfile.ZipFile(ROOT/'A391205-Upper1-v2.zip') as arc:
                for name in ['audit.py','large.py','blocks.py','finite.py','audit.log','blocks.log','finite.log']:
                    (Path(temp)/name).write_bytes(arc.read(name))
            for name in ['audit','blocks','finite']:run(Path(temp),name)
    for name in (['upper1v3','bands','upper2v2','rest','slope','compat'] if '--quick' in sys.argv else MAIN):run(ROOT,name)
    if '--extra' in sys.argv:
        for name in EXTRA:run(ROOT,name)
    print('PASS', 'partial' if '--quick' in sys.argv else 'full')
