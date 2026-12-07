"""Read-only selection and evidence controller. No automatic certification."""
import json, re, pathlib, os
ROOT = pathlib.Path(__file__).resolve().parents[1]
def load(name):
    return json.loads((ROOT/"inventory"/name).read_text())
bp = load("MANUSCRIPT_BLUEPRINT.json")
plan = load("BLUEPRINT_TRACKS.json")
nodes = {n["id"]: n for n in bp["nodes"]}
reg = (ROOT/"inventory/MANUSCRIPT_CERTIFICATION_43.md").read_text()
rows = re.findall(r"^- \[([ x])\] #(\d+), line (\d+), (\w+), \x60([^\x60]+)\x60", reg, re.M)
# Only the initial checklist, not historical prose/checklists.
rows = rows[:43]
assert len(rows)==43 and len({int(r[1]) for r in rows})==43
assert len(nodes)==56 and sum(n["scope"]=="internal" for n in nodes.values())==43
for checked,i,line,kind,label in rows:
    n = nodes[int(i)]
    assert n["label"]==label and n["statement_lines"][0]==int(line), (i,label)
done = {int(i) for checked,i,*_ in rows if checked=="x"}
open_ids = {int(i) for checked,i,*_ in rows if checked==" "}
def exists(m):
    return (ROOT/("PaperIIClean/"+m.replace(".","/")+".lean")).is_file()
for t in plan["priority"]+plan["follow_on"]:
    assert t["id"] in open_ids|done and exists(t["module"]), t
for t in plan["literature"]:
    assert all(i in nodes for i in t["inputs"]) and all(exists(m) for m in t["modules"]), t
# Priority work proceeds even with open dependencies: it develops/audits
# components, never claims eligibility for a manuscript certificate.
selected = [dict(t, mode="priority-development") for t in plan["priority"] if t["id"] in open_ids]
# Once priority statements close, select mapped successors with all
# explicitly referenced internal nodes closed. Explicit refs are only a
# lower bound on the dependencies; semantic review remains mandatory.
for t in plan["follow_on"]:
    if len(selected)>=7: break
    i=t["id"]
    if i in open_ids and all(j in done or nodes[j]["scope"]=="cited_input" for j in nodes[i]["explicit_statement_references"]):
        selected.append(dict(t,mode="successor-candidate"))
for t in selected:
    n=nodes[t["id"]]
    t["label"]=n["label"]
    t["open_references"]=[j for j in n["explicit_statement_references"] if j not in done]
literature=[{"track":t["track"],"modules":" ".join(t["modules"])} for t in plan["literature"]]
report={"recorded_certificates":len(done),"open":sorted(open_ids),"selected":selected,"literature":plan["literature"],"notice":"Only candidate work is selected. Successful builds do not change the register."}
out=ROOT/"reports"; out.mkdir(exist_ok=True)
(out/"blueprint-plan.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
if "GITHUB_OUTPUT" in os.environ:
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        print("statements="+json.dumps({"include":selected},separators=(",",":")),file=f)
        print("has_statements="+str(bool(selected)).lower(),file=f)
        print("literature="+json.dumps({"include":literature},separators=(",",":")),file=f)
