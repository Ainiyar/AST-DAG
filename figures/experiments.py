"""Generate the session and support comparisons from individual measurements."""
from pathlib import Path
from statistics import median
import csv
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
p=Path(__file__).resolve().parent
def load(f):
    with open(p.parent/'study'/('new_'+f+'.csv'),newline='')as file:return list(csv.DictReader(file))
runs=load('individual')
sweep=[r for r in load('sweep')if r['job']=='overlap']
ink,slate,orange,teal,pale='#162f42','#405b70','#99440d','#00695d','#d5dfe5'
mpl.rcParams.update({'pdf.fonttype':42,'font.size':8,'font.family':'DejaVu Sans','text.color':ink,'axes.labelcolor':slate,'xtick.color':slate,'ytick.color':slate})
def style(a):
    for side in a.spines.values():side.set_visible(False)
    a.tick_params(length=0,pad=3,labelsize=7.5)
    a.set_axisbelow(True)
def legend(fig,series,loc):
    h=[Line2D([],[],marker=m,label=n,color=c,lw=0,ms=5) for m,c,n in series]
    fig.legend(handles=h,loc='center',bbox_to_anchor=loc,frameon=False,ncol=len(series),handletextpad=.15,columnspacing=1.7,fontsize=7.8)
def point(a,data,y,marker,c):
    a.plot([min(data),max(data)],[y]*2,color=c,lw=1.1,solid_capstyle='round')
    a.plot(median(data),y,marker,ms=4.8,mew=.35,mec='white',color=c,clip_on=False)
fig=plt.figure(figsize=(158/25.4,59/25.4))
legend(fig,[('s',orange,'Shared pass'),('o',teal,'Local difference')],(.5,.935))
for i,(job,title,lim,ticks)in enumerate([('A','a    Spoon \u00b7 constructor',6.4,[0,2,4,6]),('H','b    Checkstyle \u00b7 annotation',2.86,[0,1,2])]):
    ax=fig.add_axes([.105+.483*i,.20,.385,.535])
    style(ax)
    ax.set_title(title,loc='left',fontsize=8.6,fontweight='bold',pad=6)
    ax.set(xlim=(0,lim),xticks=ticks,yticks=[2,1,0],yticklabels=['First','Second','Eleventh'],ylim=(-.45,2.45),xlabel='Session time (s)')
    ax.grid(axis='x',color=pale,lw=.55)
    for y,pos in [(2,1),(1,2),(0,11)]:
        ax.axhline(y-.5,ls=':',lw=.6,color=pale)
        vals=[]
        for arm in ['P','TP']:
            data=[float(r['session_s'])for r in runs if r['job']==job+str(pos) and r['arm']==arm]
            assert len(data)==4
            vals.append(data)
        for u,v in zip(*vals):ax.plot([u,v],[y+.105,y-.105],c='#acc1c7',lw=.65,zorder=1)
        for arr,dy,m,c in zip(vals,[.105,-.105],['s','o'],[orange,teal]):
            point(ax,arr,y+dy,m,c)
            if pos!=1 or dy>0:
                value=median(arr)
                anchor=value-(.17 if i==0 else .08)
                if pos!=1 and dy>0 and i==1:anchor=value+.065
                offset=.17 if dy>0 else -.17
                from decimal import Decimal,ROUND_HALF_UP
                label=str(Decimal(str(round(value,4))).quantize(Decimal('0.01'),rounding=ROUND_HALF_UP))
                if pos==1 and i==0:label+=' / '+str(Decimal(str(round(median(vals[1]),4))).quantize(Decimal('0.01'),rounding=ROUND_HALF_UP))
                ax.text(anchor,y+dy+offset,label,fontsize=6.8,ha='left' if anchor>value else 'right',va='center',color=slate if pos==1 else c)

fig.savefig(p/'order.pdf')
plt.close(fig)
fig=plt.figure(figsize=(158/25.4,71/25.4))
legend(fig,[('s',orange,'Changed path'),('o',teal,'Local difference'),('D',slate,'Changed answer')],(.50,.945))
ks=[0,1,8,32,64,96,128]
for col in range(2):
    a=fig.add_axes([.10+.49*col,.17,.385,.60])
    style(a)
    a.set_title(['a    Files per edit, alternate names masked','b    Time for both edits, unmasked (ms)'][col],loc='left',fontsize=7.9,fontweight='bold',pad=9)
    a.set(ylim=(-.5,6.5),yticks=list(range(7)),yticklabels=ks[::-1])
    a.set_ylabel('Files with a local variable',fontsize=7.6)
    a.set_xticks([0,32,64,96,128] if col==0 else [0,30,60,90,120])
    a.set_xlim((-4,132) if col==0 else (-4,124))
    a.grid(axis='x',color=pale,lw=.55)
    for y,k in enumerate(reversed(ks)):
        a.axhline(y-.5,ls=':',lw=.6,color=pale)
        for arm,dy,m,c,key in [('TT',.21,'s',orange,'hits'),('TP',0,'o',teal,'hits'),('TP',-.21,'D',slate,'changes')]:
            if col==1 and key=='changes':continue
            rows=[r for r in sweep if int(r['mask'])==1-col and int(r['k'])==k and r['arm']==arm]
            assert len(rows)==8
            data=[float(r['wall_ms' if col else key])for r in rows]
            point(a,data,y+(dy if not col else (dy-.105)*1.4),m,c)
        if col==1 and k==32:
            a.text(31,y-.13,'23.45',color=teal,fontsize=7,va='center')
            a.text(70,y+.16,'76.99',color=orange,fontsize=7,va='center',ha='right')
fig.savefig(p/'overlap.pdf')
plt.close(fig)
