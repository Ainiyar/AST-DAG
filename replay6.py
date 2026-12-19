"""Recreate any extension schedule in a new directory and compare to the archived oracle."""
import os,sys,argparse,zipfile,json,shutil,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parent
ex=zipfile.ZipFile(base/'extension.zip')
m=zipfile.ZipFile(base/'measurements.zip')
p=argparse.ArgumentParser()
p.add_argument('job',choices=sorted({f.split('/')[1].split('-')[0] for f in ex.namelist() if f.endswith('/result.json')}))
p.add_argument('--exe',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
p.add_argument('--repos',type=Path,default=Path('repos'))
p.add_argument('--full',action='store_true',help='Replay all paired rotations for this job on distinct available CPUs.')
p.add_argument('--serial',action='store_true',help='Replay the serial follow-up for this job, in its recorded order.')
args=p.parse_args()
assert __debug__, 'Run with assertions enabled'
assert not (args.full and args.serial)
exe=args.exe.resolve();dest=args.output.resolve();repos=args.repos.resolve()
assert exe.is_file()
j=args.job
if j.startswith('calls'):
    kind='density';key='K';directory='files/'+j[5:];rules='calls';plan='density'
elif j.startswith(('Ap','Hp')):
    name='spoon' if j[0]=='A' else 'checkstyle'
    kind='java';key=name+'/0';directory=name;rules='old/rules' if j[0]=='A' else 'old/hrules';plan='prefix'
else:
    key=j[:2];kind='python';directory=json.loads(ex.read('pyinputs.json'))[key]['name']
    rules=j[2:];plan=rules+'_plan'
schedule=json.loads(ex.read(('serial' if args.serial else plan)+'.json'))['plan']
blocks=[[x for x in b if x[0]==j and x[1]!='O']for b in schedule]
blocks=[b for b in blocks if b]
assert blocks, 'Job not scheduled in this comparison'
dest.mkdir(parents=True)
def transfer(z,name,target):
    target=dest/target
    target.parent.mkdir(exist_ok=True,parents=True)
    target.write_bytes(z.read(name))
def group(z,folder):
    for fn in z.namelist():
        if fn.startswith(folder+'/') and not fn.endswith('/'):
            assert '..' not in Path(fn).parts
            transfer(z,fn,fn)
archive=m if kind=='java' else ex
group(archive,rules)
if kind=='density':group(ex,directory)
else:
    files=repos/directory
    assert files.is_dir(),files
    for fn in ['blob-shas.txt','timeline.tsv']:
        transfer(archive,directory+'/'+fn,directory+'/'+fn)
    (dest/directory/'git-source.txt').write_text(str(files)+'\n')
(dest/'bench.repos').write_text(key+'\t'+str(dest/directory)+'\n')
transfer(ex,j+'.tsv',j+'.tsv')
transfer(ex,'run.py','run.py')
os.chdir(dest)
spec=importlib.util.spec_from_file_location('run',dest/'run.py')
run=importlib.util.module_from_spec(spec);spec.loader.exec_module(run)
run.exe=str(exe)
run.source=lambda _:('bench',rules)
cpus=sorted(os.sched_getaffinity(0))
run.one(j,'O',0,cpus[0])
oracle=json.loads(ex.read(f'runs/{j}-O-0/result.json'))
rec=json.loads((dest/f'runs/{j}-O-0/result.json').read_bytes())
assert rec['frames']==oracle['frames'] and rec['output']==oracle['output']
if args.full:
    ids=sorted({x[3] for b in blocks for x in b})
    assert len(cpus)>=len(ids)
    mapping=dict(zip(ids,cpus))
    for b in blocks:run.batch([(job,a,r,mapping[c])for job,a,r,c in b])
elif args.serial:
    for b in blocks:
        for job,a,r,c in b:run.one(job,a,r,cpus[0])
else:
    for job,a,r,c in blocks[0]:run.one(job,a,r,cpus[0])
print('PASS. Native replay matches the archived stream and all tested plans agree.')
