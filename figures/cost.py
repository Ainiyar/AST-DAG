"""Each symbol represents a median. Whiskers show the observed range."""
from pathlib import Path
import csv
from statistics import median
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
p=Path(__file__).resolve().parent
def data(name):return list(csv.DictReader((p.parent/'study'/(name+'.csv')).read_text().splitlines()))
tests,serial=data('trials'),data('serial')
ink,slate,orange,teal,pale='#162f42','#405b70','#99440d','#00695d','#d5dfe5'
mpl.rcParams.update({'pdf.fonttype':42,'font.size':7.8,'font.family':'DejaVu Sans','text.color':ink,'axes.labelcolor':slate,'xtick.color':slate,'ytick.color':slate})
def style(a):
    for side in a.spines.values():side.set_visible(False)
    a.tick_params(length=0,pad=3,labelsize=7.3)
    a.set_axisbelow(True)
    a.grid(axis='y',color=pale,lw=.5)
groups=[('F','s',orange,'File bitmap'),('TT','o',teal,'L2 postings')]
fig=plt.figure(figsize=(158/25.4,61/25.4))
fig.legend(handles=[Line2D([],[],marker=m,label=n,color=c,lw=1,ms=4) for _,m,c,n in groups],loc='center',bbox_to_anchor=(.5,.942),frameon=False,ncol=2)
for col,(j,title,xt,yt) in enumerate([('Ap','a   Spoon',[1,2,4,5,6,10,14],[0,4,8,12,16]),('Hp','b   Checkstyle',[1,2,4,5,6,10,14],[0,1,2,3,4]),('calls','c   Java call sites',[0,1,4,8,16,32,64,128],[0,100,200,300])]):
    a=fig.add_axes([[.061,.385,.722][col],.215,[.258,.258,.263][col],.53])
    style(a);a.set_title(title,fontsize=8.4,weight='bold',loc='left',pad=6)
    a.set_ylabel('Session (s)' if col<2 else 'Eight requests (ms)',size=7.4,labelpad=2)
    a.set_xlabel('Prefix length' if col<2 else 'Files with a call',size=7.5)
    a.set_yticks(yt)
    a.set_ylim(0,[17,4.6,380][col])
    a.set_xticks(range(len(xt)),labels=xt)
    for arm,m,c,_ in groups:
        xs=[];ym=[]
        for i,x in enumerate(xt):
            r=tests if col<2 else serial
            values=[float(row['seconds' if col<2 else 'all_ms']) for row in r if row['arm']==arm and row['job']==j+str(x)]
            assert len(values)==(4 if col<2 else 8)
            mid=i+(-.09 if arm=='F' else .09)
            a.plot([mid,mid],[min(values),max(values)],lw=1.2,c=c)
            xs.append(mid);ym.append(median(values))
        a.plot(xs,ym,lw=.9,color=c,marker=m,ms=4.2,mew=.35,mec='white')
    a.set_xlim(-.42,len(xt)-.55)
fig.savefig(p/'cost.pdf',metadata={'CreationDate':None});plt.close(fig)
