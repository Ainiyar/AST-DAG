"""Recompute the original comparisons from the submitted R3 evidence. Python 3.10+.

Run python -B check_tables.py PATH_TO_R3_ZIP to check using the original
order of the two query histories, all shards, and all three rotations.
Run python -B check_tables.py for the included CSV subset.
"""
import csv
import io
import json
import sys
from pathlib import Path
from collections import Counter
from statistics import median
from zipfile import ZipFile

if not __debug__:
    sys.exit("Run with assertions enabled.")
root=Path(__file__).resolve().parent
def rows(name):
    with (root / "study" / name).open(encoding="utf8",newline="") as f:
        return list(csv.DictReader(f))

sessions=rows("sessions.csv")
edits=rows("edits.csv")
if len(sys.argv)>1:
    with ZipFile(sys.argv[1]) as original:
        for fn in ("edits.csv","sessions.csv","attribution.csv","summary.csv"):
            assert original.read("study/"+fn)==(root/"study"/fn).read_bytes()
        with ZipFile(io.BytesIO(original.read("study/receipts.zip"))) as records:
            def item(name):
                return json.loads(records.read(name))
            pairs=item("tools/denominator.json")
            assert len(pairs)==77 and sum(x["prior_screen"] for x in pairs)==23
            for prefix in ("rules","hrules"):
                histories=item(prefix+"/original_rules.json")["families"]
                assert sum(len(h["pairs"]) for h in histories)==14
            for cell in ("A224","B264","H512"):
                for rep in range(1,4):
                    events=item(f"runs/select/{cell}-{rep}-SCR/receipt.json")["rows"]
                    width=4 if cell[0]=="H" else 3
                    assert len(events)==14*width
                    for i,row in enumerate(events):
                        if row["sparse"]=="1":
                            assert row["hit"]=="1" and i//width==10
                        if row["route"]=="equivalent":
                            assert i//width+1 in ([6] if width==4 else [4,8])
            h4=[records.read(f"hrules/slice-3-{side}.tsv") for side in [0,1]]
            assert h4[0]==h4[1] and len(h4[0].splitlines())==29
            # Diagnostic for this one archived pair, never used to certify a query.
            left,right=[records.read(f"hrules/slice-3-{side}.fallback.scm") for side in [0,1]]
            assert left!=right and left.split()==right.split()
    print("Checked the screened pairs, the equivalent routes, index residence and H edit 4 against R3.")
else:
    print("Using CSV summaries. Supply R3.zip to verify the screening counts and raw routes.")

def chosen(table,c,arm):
    return [r for r in table if r["batch"]=="select" and r["cell"]==c and r["arm"]==arm]
paths={}
for c in ("A224","B264","H512"):
    width=4 if c=="H512" else 3
    base=chosen(edits,c,"SC")
    treatment=chosen(edits,c,"SCR")
    route=[]
    for i in range(1,15):
        rowsets=[[r for r in a if int(r["edit"])==i] for a in (base,treatment)]
        assert all(len(rs)==3 for rs in rowsets)
        versions=set((int(x["eligible"]),int(x["fallback"]),int(y["fallback"]))
                     for x in rowsets[0] for y in rowsets[1])
        assert len(versions)==1
        indexed,b,s=versions.pop()
        if indexed==width:
            assert b==s==0
            route.append("indexed")
        elif b==0:
            assert s==0 and i in ([6] if width==4 else [4,8])
            route.append("equivalent")
        elif b==s:
            route.append("full")
        else:
            assert 0<=s<b and i==11
            route.append("selective")
    paths[c]=route
    x,y=[median(float(r["seconds"]) for r in chosen(sessions,c,arm)) for arm in ("SC","SCR")]
    print(c,dict(Counter(route)),"process (s)",x,y,"saving",f"{100*(x-y)/x:.1f}%")
assert paths["A224"]==paths["B264"]
coverage=Counter(paths["A224"]+paths["H512"])
assert coverage==dict(indexed=17,equivalent=3,selective=2,full=6)
print("Original routing, counting A and B once",dict(coverage))
h4time=median(float(r["time_s"]) for r in chosen(edits,"H512","SCR") if r["edit"]=="4")
assert round(h4time,2)==5.07
assert max(abs(float(r["rest_gain_s"])) for r in rows("attribution.csv"))<.52
for arm,peak in {"M":(1758196,30314072),"MC":(22,125916),"S":(5426,98768),"SC":(2,500),"DC":(22,263044)}.items():
    small,large=[[r for r in sessions if r["batch"]=="primary" and r["arm"]==arm and r["cell"]==c] for c in ("A224","A448")]
    assert len(small)==len(large)==5
    done=sum(int(r["ok"]) for r in small)
    assert done==(0 if arm=="M" else 5)
    assert {(int(r["req39_rows"]),int(r["req39_mem"])) for r in large}=={peak}
    print("Streaming comparison",arm, "A224",f"{done}/5", "A448 records and bytes",peak)
print("PASS")
