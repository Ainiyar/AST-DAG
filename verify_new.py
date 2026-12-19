"""Verify the follow-up studies in place, including the controls that exposed a mismatch."""
import csv,json,hashlib,sys,io
from pathlib import Path
from zipfile import ZipFile
from collections import Counter
from statistics import median
import audit

if not __debug__:sys.exit('Enable assertions.')
base=Path(__file__).resolve().parent
archive=ZipFile(base/'measurements.zip')
class Member:
    def __init__(self,x):self.key=x.key if isinstance(x,Member) else str(x)
    def __truediv__(self,x):return Member(self.key+'/'+str(x))
    def read_bytes(self):return archive.read(self.key)
    def read_text(self):return self.read_bytes().decode('utf8')
    def __str__(self):return self.key
    def exists(self):return self.key in archive.namelist()
def read(f):return json.loads(archive.read(f))
def records(f):
    return list(csv.DictReader(io.StringIO(archive.read(f+'.csv').decode('utf8'))))
def save(f,data):
    text=io.StringIO(newline='')
    writer=csv.DictWriter(text,fieldnames=list(data[0]))
    writer.writeheader();writer.writerows(data)
    assert text.getvalue().encode()==archive.read(f+'.csv')==(base/'study'/('new_'+f+'.csv')).read_bytes(),f
checks=read('SHA256.json')
assert set(checks)==set(archive.namelist())-{'SHA256.json'}
for name,expected in checks.items():
    assert hashlib.sha256(archive.read(name)).hexdigest()==expected,name
assert archive.read('audit.py')==(base/'audit.py').read_bytes()
audit.P=Member
audit.save=save
assert len(sys.argv)==1
audit.audit()
hist=read('history.json')
assert (len(hist),sum(bool(x) for x in hist),sum(map(len,hist)))==(16,13,94)
assert Counter(x[-1] for x in read('screen.json'))==dict(previous=9,new=72)
new=read('fresh/original_rules.json')
assert Counter(x['reason'].split(' at')[0] for x in new['unavailable'])=={'absent':4,'Invalid node type':22,'Invalid capture name':2}
assert read('correct.json')['audit']['pass']=={'slice-43-1':'statement'}
assert archive.read('guarded/slice-43-1.fallback.scm')==archive.read('fresh/slice-43-1.scm')
assert not archive.read('guarded/slice-43-1.tsv')
assert archive.read('old/hrules/slice-3-0.tsv')==archive.read('old/hrules/slice-3-1.tsv')
assert len(archive.read('old/hrules/slice-3-0.tsv').splitlines())==29
c=records('cases')
std=[x for x in c if x['job']=='checked']
primed=[x for x in c if x['job']=='primed']
assert [primed[1],primed[2],primed[3],primed[0]]+primed[4:]==sorted(primed,key=lambda x:int(x['old'].split('-')[1]))
assert [(x['old'],x['new'],x['changes'],x['blobs']) for x in std]==[(x['old'],x['new'],x['changes'],x['blobs'])for x in primed[1:4]+primed[:1]+primed[4:]]
assert sum(x['changes']=='0' for x in std)==18
for job,totals in [('checked',{'index':17,'whole':14,'equal':10,'native':3}),('primed',{'index':17,'whole':16,'equal':10,'selected':1})]:
    assert Counter(x['route'] for x in c if x['job']==job)==totals
i=0
for fam,want in zip(new['families'],[(3,0,0),(1,1,0),(6,1,4),(15,13,2),(9,0,3),(2,1,0),(4,1,1),(4,0,0)],strict=True):
    n=len(fam['pairs'])
    rc=Counter(x['route'] for x in std[i:i+n])
    assert (n,rc['index'],rc['equal'])==want
    i+=n
runs=records('individual')
assert len(runs)==228 and len({(x['job'],x['arm'],x['rep'])for x in runs})==228
assert sum(len(read('runs/{job}-{arm}-{rep}/result.json'.format(**x))['frames'])for x in runs)==4676
for j,n,out in [('DN',16,173),('DH',33,358),('DA',99,779),('A11',3,3),('H11',37,182)]:
    for x in (r for r in runs if r['job']==j and r['arm']!='P'):
        assert (x['route'],int(x['target_calls']),int(x['changes']))==('selected',n,out)
for x in runs:
    if x['job']=='lexical':assert x['changes']=='0' and int(x['target_calls'])==(2048 if x['arm']=='TP' else 0)
    if x['job'] in ('A1','H1','DNC'):assert x['route']=='native'
for x,y in [('A1','A11'),('A2','A11'),('H1','H11'),('H2','H11')]:
    order=archive.read(y+'.tsv').splitlines()
    order.insert(int(x[1])-1,order.pop(10))
    assert order==archive.read(x+'.tsv').splitlines()
sweep=records('sweep')
for m in ('0','1'):
    for k in (0,1,8,32,64,96,128):
        a,b=[[float(r['wall_ms']) for r in sweep if r['job']=='overlap' and int(r['k'])==k and r['mask']==m and r['arm']==arm] for arm in ('TT','TP')]
        assert len(a)==len(b)==8
        dif=[u-v for u,v in zip(a,b)]
        assert min(dif)>0 if k<128 else min(dif)<0<max(dif)
assert '18\t21' in archive.read('micro.log').decode()
print('PASS. All regenerated CSV files match. 228 complete comparisons, 4676 frames. 16 diagnostic discrepancies checked separately.')
