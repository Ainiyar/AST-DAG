"""Read local evidence in place. Requires Python 3.10+. Time units in column names."""
from pathlib import Path as P
import csv,json,hashlib,sys
from statistics import median as med
from collections import defaultdict,Counter
def read(p):return json.loads(P(p).read_bytes())
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def save(file,data):
    with open(file+'.csv','w',newline='')as f:
        w=csv.DictWriter(f,fieldnames=list(data[0]))
        w.writeheader();w.writerows(data)
def route(r):
    if r['route']=='equivalent':return 'equal'
    if int(r['sparse']):return 'selected'
    if r['route'].startswith('native'):return 'native'
    if r['lite_supported_endpoints']=='2':return 'index'
    return 'whole'
def summary(a,keys):
    return {k:round(med([x[k]for x in a]),6) for k in keys}
def audit():
    for p,h in read('frozen.json')['hashes'].items():
        if p.endswith(('.py','.json','.tsv')):assert sha(p)==h,p
    runs=[]; syn=[];out=[];byedit=[];counts=Counter()
    for name in ['frozen','correct','diagnostic','follow']:
        if name=='follow' and '--partial' in sys.argv:continue
        for block in read(name+'.json')['plan']:
            for job,arm,rep,cpu in block:
                d=P('runs')/f'{job}-{arm}-{rep}'
                if not (d/'result.json').exists() and '--partial' in sys.argv:continue
                r=read(d/'result.json')
                assert r['cpu']==cpu and r['job']==job and r['arm']==arm and r['rep']==rep
                assert sha(d/'requests.tsv')==r['log'] and (d/'time').read_text().split()==r['seconds']
                rows=list(csv.DictReader((d/'requests.tsv').read_text().splitlines(),delimiter='\t'))
                frames=r['frames']
                assert [f['key']for f in frames]==[x.split('\t') for x in P(job+'.tsv').read_text().splitlines()]
                assert len(rows)==len(frames)
                if arm=='O':continue
                ref=read(f'runs/{job}-O-0/result.json')
                bad=[i for i,(x,y)in enumerate(zip(frames,ref['frames']))if x!=y]
                if job=='extra':
                    assert bad==[43] and frames[-1]['changes']==(25382 if arm=='F' else 3007)
                    assert ref['frames'][-1]['changes']==28814
                    counts['before']+=1;continue
                assert not bad and ref['output']==r['output'],d
                counts['runs']+=1;counts['frames']+=len(rows)
                idx=([int(job[1:])-1] if job[0] in 'AH' else [0] if job=='DNC' else [1] if job.startswith('D') else list(range(4,8)) if job=='lexical' else [0])
                focal=[rows[i] for i in idx]
                def num(k,rr=rows):return sum(int(a[k]) for a in rr)
                def ms(k,rr=rows):return round(1000*sum(float(a[k])for a in rr),6)
                meta=dict(job=job,arm=arm,rep=rep)
                runs.append(dict(**meta,session_s=float(r['seconds'][0]),rss_mib=int(r['seconds'][1])/1024,first_live_mib=int(rows[0]['resident_bytes'])/2**20,build_ms=ms('index_s'),fallback=num('fallback_parses'),target_ms=ms('wall_s',focal),target_calls=num('fallback_parses',focal)+num('build_parses',focal),changes=sum(frames[i]['changes']for i in idx),route=route(focal[0])))
                if job in ('checked','primed') and arm=='TP' and rep==1:
                    for i,(f,row)in enumerate(zip(frames,rows)):
                        byedit.append(dict(job=job,n=i+1,old=f['key'][1],new=f['key'][2],route=route(row),changes=f['changes'],blobs=f['blobs'],parses=int(row['fallback_parses'])+int(row['build_parses'])))
                if job not in ('overlap','profile'):continue
                trace={}
                if job=='profile':
                    for s in (d/'err').read_text().splitlines():
                        if s.startswith('select '):
                            _,i,n,t=s.split()
                            assert int(rows[int(i)]['fallback_parses'])==int(n)
                            trace[int(i)]=int(t)
                for i in range(1,42,3):
                    pair=rows[i:i+2]
                    k,m=map(int,pair[0]['shard'][1:].split('m'))
                    hits=k if arm=='TP' else 128
                    change=(k+1)//2 if m else k
                    for a,f in zip(pair,frames[i:i+2]):
                        assert int(a['fallback_parses'])==hits and int(a['hit'])==1 and f['blobs']==f['changes']==change
                        assert int(a['sparse'])==int(arm!='P')
                    syn.append(dict(**meta,k=k,mask=m,hits=hits,changes=change,wall_ms=ms('wall_s',pair),select_us=(trace[i]+trace[i+1])/1000 if trace else 0))
    save('individual',runs);save('cases',byedit);save('sweep',syn)
    for j,a in sorted(set((x['job'],x['arm'])for x in runs)):
        q=[x for x in runs if (x['job'],x['arm'])==(j,a)]
        out.append(dict(job=j,arm=a,n=len(q),**summary(q,'session_s rss_mib first_live_mib build_ms fallback target_ms target_calls changes'.split()),route=q[0]['route'],lo=min(x['session_s']for x in q),hi=max(x['session_s']for x in q)))
    save('summary',out)
    for j in ('checked','primed'):
        print(j,Counter(x['route']for x in byedit if x['job']==j))
    print(counts)
    for x in out:
        if x['job'] in ('overlap','profile'):continue
        print(' '.join(str(round(v,3)) if type(v)==float else str(v) for v in x.values()))
    for m in [0,1]:
        for k in (0,1,8,32,64,96,128):
            print(m,k,*[round(med([x['wall_ms']for x in syn if x['job']=='overlap' and (x['k'],x['mask'],x['arm'])==(k,m,a)]),3)for a in ['P','F','TT','TP']])
if __name__=='__main__':audit()
