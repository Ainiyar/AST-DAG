"""Draw the execution paths and the paired cost decomposition."""
from pathlib import Path
from statistics import median as med
import csv
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle,FancyArrowPatch
p=Path(__file__).resolve().parent
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8,'font.family':'DejaVu Sans'})
ink,slate,orange,teal,pale='#162f42','#405b70','#99440d','#00695d','#d5dfe5'
def board(h):
    f=plt.figure(figsize=(158/25.4,h/25.4))
    a=f.add_axes([0,0,1,1])
    a.set(xlim=(0,158),ylim=(0,h));a.axis('off')
    return f,a
def t(x,y,s,c=ink,w='normal',sz=8,ha='center'):
    ax.text(x,y,s,ha=ha,va='center',size=sz,color=c,weight=w)
def box(x,y,w,h,title,sub,c=ink,bg='#f2f6f8'):
    ax.add_patch(Rectangle((x,y),w,h,lw=.7,fc=bg,ec=c))
    t(x+w/2,y+h/2+2,title,c,'bold',8)
    t(x+w/2,y+h/2-2,sub,ink,sz=7.15)
def line(x,y,u,v,c=slate,arrow=True):
    ax.add_patch(FancyArrowPatch((x,y),(u,v),lw=.85,shrinkA=0,shrinkB=0,arrowstyle='-|>' if arrow else '-',mutation_scale=7,color=c))
fig,ax=board(70)
box(1,56,43,13,'Two query versions','Fixed source contents')
box(56,56,47,13,'Compare patterns','Find affected names')
box(115,56,42,13,'Equivalent queries','Empty difference',slate)
line(44,62.5,56,62.5);line(103,62.5,115,62.5)
line(79.5,56,79.5,49.5,arrow=False);line(24,49.5,134,49.5,arrow=False)
for x,cap in [(24,'Both slices indexed'),(79.5,'Shared residual'),(134,'Other cases')]:
    t(x if x!=79.5 else 82,52.6,cap,slate,'bold',7.3,'center' if x!=79.5 else 'left')
    line(x,49.5,x,44)
box(1,30,46,14,'Read positions','Recover keys by file',teal,'#e9f5f2')
box(56,30,47,14,'Select files','Path hits or unequal sets',teal,'#e9f5f2')
box(111,30,46,14,'Evaluate each file','Shared pass or native trees',orange,'#fff4e7')
box(56,11,47,13,'Verify candidates','Both full queries on one tree',orange,'#fff4e7')
line(79.5,30,79.5,24)
for x in [24,134]:line(x,30,x,7,arrow=False)
line(24,7,134,7,arrow=False);line(79.5,11,79.5,7,arrow=False);line(79.5,7,79.5,4.5)
t(79.5,2,'Per file, emit the byte ranges that gain or lose a capture name',ink,'bold',8.1)
t(24,17.5,'',teal)

fig.savefig(p/'service.pdf',metadata={'CreationDate':None});plt.close(fig)
