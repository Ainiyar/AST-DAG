"""Read nested evidence without extracting large histories. Run with Python 3.10 or higher."""
from pathlib import Path
import io,sys,zipfile,csv,hashlib,json
from statistics import median as med
from collections import Counter,defaultdict
if not __debug__:sys.exit('Enable assertions')
root=Path(__file__).resolve().parent
d=root/'study'
r5=zipfile.ZipFile(root/'measurements.zip')
orig=zipfile.ZipFile(Path(sys.argv[1]) if len(sys.argv)>1 else root/'AST-DAG-R3.zip')
r3=zipfile.ZipFile(io.BytesIO(orig.read('study/receipts.zip')))
def write(name,ls):
    f=io.StringIO(newline='')
    w=csv.DictWriter(f,fieldnames=list(ls[0]))
    w.writeheader();w.writerows(ls)
    p=d/(name+'.csv')
    if p.exists():assert p.read_bytes()==f.getvalue().encode(),p
    else:p.write_bytes(f.getvalue().encode())
def data(name):return list(csv.DictReader((d/(name+'.csv')).read_text().splitlines()))
def get(z,f):return json.loads(z.read(f))
def rows(z,f):return list(csv.DictReader(z.read(f).decode().splitlines(),delimiter='\t'))
def route(row):
    return ('equivalent' if row['route']=='equivalent' else 'native' if row['route'].startswith('native') else 'selective' if row['sparse']=='1' else 'direct' if row['lite_supported_endpoints']=='2' else 'pass')
def assignment(z,folder,names,label,rs):
    plans=[line.split('\t') for line in z.read(names).decode().splitlines()]
    assert len(plans)==len(rs)
    out=[]
    for i,(rule,row) in enumerate(zip(plans,rs),1):
        assert rule[1]==row['rule'],(rule,row['rule'])
        def arms(key):
            return [z.read(folder+'/'+name+'.'+key) for name in rule[2:4]]
        reason=route(row)
        residual=arms('fallback.scm')
        aux=any(x.strip() for k in ['text.tsv','branches.tsv'] for x in arms(k))
        common=residual[0]==residual[1] and bool(residual[0].strip())
        if reason=='pass':
            reason='auxiliary' if aux else 'different' if residual[0]!=residual[1] else 'empty' if not common else 'local'
        if reason=='selective':assert common and not aux
        out.append(dict(panel=label,edit=i,old=rule[0],new=rule[1],route=route(row),group=reason,auxiliary=int(aux),same_nonempty=int(common),resident_hit=row['hit']))
    print(label,Counter(x['group']for x in out))
    return out
def earlier():
    def lookup(k):
        return {(x['cell'],x['arm'],x['rep']):float(x.get('seconds',x.get('time_s'))) for x in data(k) if x['batch']=='select' and x['arm'] in ('SC','SCR') and x.get('edit','11')=='11'}
    S=lookup('sessions');E=lookup('edits')
    work=[];ledger=[]
    for c,n in [('A224',3),('B264',3),('H512',4)]:
        values=[]
        for rep in '123':
            a,b=[(c,q,rep)for q in ('SC','SCR')]
            x=dict(panel=c[0],rep=rep,session0=S[a],session1=S[b],edit0=E[a],edit1=E[b],share=100*E[a]/S[a],saving=100*(1-S[b]/S[a]),remainder=(S[a]-E[a])-(S[b]-E[b]))
            values.append(x);work.append(x)
            folder=f'runs/select/{c}-{rep}-SCR/'
            r=get(r3,folder+'receipt.json')['rows']
            assert len(r)==14*n
            for i in range(0,len(r),n):assert len({route(y)for y in r[i:i+n]})==1
            if rep=='1':
                batch=assignment(r3,'hrules' if n==4 else 'rules',folder+'names.tsv',c[0],r[::n])
                if c[0]=='B':assert [x['route'] for x in ledger]==[x['route'] for x in batch]
                else:ledger.extend(batch)
            assert [route(y) for y in r[::n]]==[x['route']for x in batch]
        print(c,'medians',*[round(med(x[k] for x in values),4) for k in ['share','saving','remainder']])
    assert max(abs(t['remainder']) for t in work)<.52
    write('cost_shares',work)
    native=rows(r5,'runs/checked-TP-1/requests.tsv')
    ledger.extend(assignment(r5,'guarded','guarded/affected_captures.tsv','N',native))
    assert Counter(x['route']for x in ledger)=={'direct':34,'equivalent':13,'selective':2,'pass':20,'native':3}
    write('java_paths',ledger)
    print('Java',Counter(x['group']for x in ledger))
    for x in ledger:
        if x['route'] in ('native','pass'):print(x['panel'],x['edit'],x['group'],x['same_nonempty'])
def fresh():
    z=zipfile.ZipFile(root/'extension.zip')
    def sha(f):return hashlib.sha256(z.read(f)).hexdigest()
    sums=get(z,'SHA256.json')
    assert set(sums)==set(z.namelist())-{'SHA256.json'}
    for k,v in sums.items():assert sha(k)==v,k
    saved=[];pyrec=[];byrun={};stat=Counter()
    for name,f in [('prefix','prefix.py'),('density','density.py'),('probe_plan','python_study.py'),('tags_plan','python_study.py'),('serial','serial.py')]:
        cfg=get(z,name+'.json')
        assert cfg['script']==sha(f)
        counts=Counter()
        for block in cfg['plan']:
            for j,a,r,c in block:
                p=f'runs/{j}-{a}-{r}/'
                meta=get(z,p+'result.json')
                assert (j,a,r,c)==tuple(meta[k] for k in ('job','arm','rep','cpu'))
                assert sha(p+'requests.tsv')==meta['log'] and z.read(p+'time').decode().split()==meta['seconds']
                frames=meta['frames'];rs=rows(z,p+'requests.tsv')
                assert len(rs)==len(frames)
                assert [x['key'] for x in frames]==[line.split('\t') for line in z.read(j+'.tsv').decode().splitlines()]
                if a=='O':stat['references']+=1;continue
                o=get(z,f'runs/{j}-O-0/result.json')
                assert frames==o['frames'] and meta['output']==o['output'],p
                stat['comparisons']+=1;stat['frames']+=len(rs);counts['runs']+=1;counts['frames']+=len(rs)
                def ms(rows):return sum(float(x['wall_s'])for x in rows)*1000
                def n(rows):return sum(int(x['fallback_parses'])for x in rows)
                rec=dict(study=name,job=j,arm=a,rep=r,cpu=c,seconds=float(meta['seconds'][0]),rss_mib=int(meta['seconds'][1])/1024,first_ms=ms(rs[:1]),later_ms=ms(rs[1:]),all_ms=ms(rs),parses=n(rs),second_parses=n(rs[1:2]),changes=sum(x['changes'] for x in frames),live_mib=int(rs[0]['resident_bytes'])/2**20)
                saved.append(rec)
                byrun[j,a,r]=rs
                if name=='density' or j.startswith('calls'):
                    k=int(j[5:])
                    assert len(rs)==8 and all(x['changes']==x['blobs']==k for x in frames)
                    assert n(rs)==(8*k if a=='F' else 0)
                elif name=='probe_plan':
                    assert len(rs)==5 and not frames[3]['changes'] and not frames[4]['changes']
                    assert frames[1]['changes']==frames[2]['changes']
                    for i in [1,3]:
                        q=rs[i:i+2]
                        assert n(q)==2*int(q[0]['fallback_parses'])
                        pyrec.append(dict(job=j,arm=a,rep=r,common=int(i==3),ms=ms(q),parses_each=n(q)//2,keys_each=frames[i]['changes'],changed_blobs=frames[i]['blobs']))
                elif name in ('prefix','serial'):
                    seq=z.read(j[0]+'11.tsv').splitlines()
                    k=j[2:]
                    seq=seq[:int(k)] if k.isdigit() else [seq[0],seq[{'Apwide':5,'Aprare':4,'Hpwide':4,'Hprare':2}[j]]]
                    assert z.read(j+'.tsv').splitlines()==seq
        print(name,counts)
    print(stat)
    assert stat==dict(references=32,comparisons=544,frames=3976)
    serial=[x for x in saved if x['study']=='serial']
    saved=[x for x in saved if x['study']!='serial']
    write('trials',saved);write('python_probe',pyrec);write('serial',serial)
    for j in sorted({x['job']for x in serial}):
        print('serial',j,*[[round(med(x[k]for x in serial if x['arm']==a and x['job']==j),4) for k in ('seconds','first_ms','later_ms','all_ms')] for a in ('F','TT')])
    series=get(z,'releases.json')
    changes=[[b,a]for path in series for a,b in zip(path[1:],path) if a['text'] and b['text'] and a['text']!=b['text']]
    assert changes==get(z,'history.json') and len(changes)==23
    assert len(get(z,'tags/original_rules.json')['unavailable'])==5
    routes=assignment(z,'tags','tags/affected_captures.tsv','Python',byrun['fltags','TP',1])
    for (j,a,r),record in byrun.items():
        if j.endswith('tags') and a in ('TT','TP'):
            assert [route(t) for t in record]==[x['route']for x in routes]
    write('python_paths',routes)
    for q in ['fl','pt','rq']:
        print(q,'changed requests',sum(t['changes']!=0 for t in get(z,'runs/'+q+'tags-O-0/result.json')['frames']))
        for i in (0,1):
            for a in ('P','F','TT','TP'):
                v=[x for x in pyrec if x['job']==q+'probe' and x['common']==i and x['arm']==a]
                print(q,i,a,v[0]['parses_each'],v[0]['keys_each'],round(med(x['ms'] for x in v),3))
    for j in sorted({x['job'] for x in saved}):
        def col(a,k):return [r[k] for r in saved if r['arm']==a and r['job']==j]
        print(j,*[[round(med(col(a,k)),4)for k in ['seconds','first_ms','later_ms','all_ms','parses','second_parses']]for a in ('F','TT')])
if __name__=='__main__':
    earlier()
    if (root/'extension.zip').exists():fresh()
