"""Draw the edit and session comparisons from the R3 select schedule."""
from pathlib import Path
from statistics import median
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

here = Path(__file__).resolve().parent
def load(name):
    with (here.parent/'study'/name).open(encoding='utf8') as f:
        return [r for r in csv.DictReader(f) if r['batch']=='select' and r['arm'] in ('SC','SCR')]
sessions=load('sessions.csv')
edits=load('edits.csv')
assert len(sessions)==18 and len(edits)==252
plt.rcParams.update({'pdf.fonttype':42,'font.family':'DejaVu Sans','font.size':8})
ink='#162f42'
slate='#405b70'
orange='#99440d'
teal='#00695d'
pale='#d5dfe5'
fig=plt.figure(figsize=(158/25.4,77/25.4))
def label(x,y,s,color=ink,sz=8,wt='normal',align='center'):
    fig.text(x,y,s,fontsize=sz,color=color,weight=wt,va='center',ha=align)
def tidy(ax):
    for side in ax.spines.values(): side.set_visible(False)
    ax.tick_params(length=0,pad=3,labelsize=7.3,colors=slate)
    ax.set_axisbelow(True)
def times(table,cell,arm,field,edit=None):
    rows=[r for r in table if r['cell']==cell and r['arm']==arm and
          (edit is None or int(r['edit'])==edit)]
    assert sorted(r['rep'] for r in rows)==['1','2','3']
    return [float(r[field])for r in sorted(rows,key=lambda x:x['rep'])]

label(.005,.942,'Replay',wt='bold',align='left')
label(.301,.942,'(a) Baseline by edit',wt='bold')
label(.556,.942,'(b) Edit 11',wt='bold')
label(.839,.942,'(c) Complete session',wt='bold')
label(.302,.868,'Seconds',slate,7.45)
label(.557,.868,'Seconds',slate,7.45)
label(.839,.868,'Seconds',slate,7.45)
for row,cell in enumerate(('A224','B264','H512')):
    y=.632-.233*row
    ay=y+.084
    before,after=[times(sessions,cell,arm,'seconds')for arm in ('SC','SCR')]
    med0,med1=median(before),median(after)
    assert len(before)==len(after)==3
    label(.005,ay+.049,cell[0],ink,9.5,'bold','left')
    label(.005,ay-.026,cell[1:]+' MiB',slate,7.3,'normal','left')
    a=fig.add_axes([.156,y,.289,.17])
    tidy(a)
    a.set_xlim(.35,14.65)
    a.set_ylim(-.28,14.7)
    a.set_yticks([0,7,14])
    a.set_xticks([1,4,7,11,14])
    a.grid(axis='y',lw=.55,color=pale)
    if row!=2: a.tick_params(labelbottom=False)
    else:
        a.get_xticklabels()[3].set_weight('bold')
        a.get_xticklabels()[3].set_color(orange)
    for i in range(1,15):
        col=orange if i==11 else slate
        v=median(times(edits,cell,'SC','time_s',i))
        a.bar(i,v,width=.62,color=col,edgecolor='none')
        a.plot([i-.305,i+.305],[v,v],lw=.65,color=col,solid_capstyle='butt')
    for arm,col,marker,shift,fmt in [('SC',orange,'s',.041,'.2f'),('SCR',teal,'o',-.042,'.3f')]:
        m=median(times(edits,cell,arm,'time_s',11))
        label(.627,ay+shift,format(m,fmt),col,8.5,'bold','right')
        fig.add_artist(Line2D([.498],[ay+shift],marker=marker,color=col,ms=4,ls='none',transform=fig.transFigure))
    b=fig.add_axes([.675,y,.297,.17])
    tidy(b)
    b.set_ylim(-.6,2.6)
    b.set_xlim(0,40)
    b.set_xticks([0,10,20,30,40])
    b.set_yticks([])
    b.grid(axis='x',color=pale,lw=.55)
    if row!=2: b.tick_params(labelbottom=False)
    for i,(v0,v1) in enumerate(zip(before,after)):
        b.plot([v1,v0],[2-i,2-i],color='#93a5b4',lw=1.2)
        for v,col,marker in [(v1,teal,'o'),(v0,orange,'s')]:
            b.plot(v,2-i,marker=marker,color=col,ms=4.4,mec='white',mew=.4)
    for v,col,halign,off in [(med0,orange,'left',1.6),(med1,teal,'right',-1.6)]:
        b.text(v+off,1,f'{v:.2f}',ha=halign,va='center',color=col,size=7.9,weight='bold',clip_on=False)
label(.300,.036,'Edit number',slate,7.6)
for x,c,marker,s in [(.487,orange,'s','Whole shard'),(.727,teal,'o','Candidate files')]:
    fig.add_artist(Line2D([x],[.036],marker=marker,color=c,ms=4.3,ls='none',transform=fig.transFigure))
    label(x+.019,.036,s,c,7.8,'normal','left')
fig.savefig(here/'replay.pdf',metadata={'CreationDate':None,'ModDate':None})
