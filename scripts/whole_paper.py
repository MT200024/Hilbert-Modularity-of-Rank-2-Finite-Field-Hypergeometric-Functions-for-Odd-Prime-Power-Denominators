"""Paper II evidence collection. This program never awards a manuscript certificate."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from verification_report import parse, self_test

PLAN = json.loads(Path("inventory/whole-paper.json").read_text())
PRIOR = Path(".prior")
REPORT = Path("reports")
TRACKS = PLAN["tracks"]
MODULES = PLAN["modules"]
SHA = os.environ.get("GITHUB_SHA", "local")
RUN = os.environ.get("GITHUB_RUN_ID", "local")
OPEN = [i for t, ids in TRACKS.items() if t not in ("G", "H") for i in ids]
WORKERS = {str(i): [i] for i in OPEN}
WORKERS.update({t: TRACKS[t] for t in ("G", "H")})
DECLS = PLAN["declarations"]
SUPPORT = Path("proofs")

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def dump(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def validate():
    require(set(TRACKS) == set("ABCDEFGH"), "Missing track")
    ids = sorted(i for group in TRACKS.values() for i in group)
    require(ids == list(range(1,57)) and set(MODULES) == set(map(str,ids)), "Label omission or duplication")
    require(all(ms and all(re.fullmatch(r'[A-Za-z0-9_.]+',m) for m in ms) for ms in MODULES.values()), "Invalid target")
    require(Path("lean-toolchain").read_text().strip()=="leanprover/lean4:v4.36.0","Unexpected toolchain")
    inv = PRIOR / "inventory"
    bp = json.loads((inv/"MANUSCRIPT_BLUEPRINT.json").read_text())
    nodes = {n["id"]:n for n in bp["nodes"]}
    require(len(bp["nodes"])==56 and sorted(nodes)==ids, "Invalid blueprint")
    reg = (inv/"MANUSCRIPT_CERTIFICATION_43.md").read_text()
    rows = re.findall(r"^- \[([ x])\] #(\d+), line (\d+), (\w+), `([^`]+)`",reg,re.M)[:43]
    require(len(rows)==43 and len({r[1] for r in rows})==43,"Register incomplete")
    for flag, i, line, kind, label in rows:
        row=nodes[int(i)]
        require((label,int(line),kind)==(row["label"],row["statement_lines"][0],row["kind"]), "Register drift "+i)
        require(row["scope"]=="internal" and (flag=="x")== (int(i) in TRACKS["H"]), "Historical status mismatch "+i)
    require(len(TRACKS["G"])==13 and len(TRACKS["H"])==17,"Scope mismatch")
    for i,n in nodes.items():
        require((i in TRACKS["G"])==(n["scope"]=="cited_input"),"Input scope mismatch")
        if n["scope"]=="internal":
            require((i in TRACKS["H"])==n["recorded_status"].endswith("_frozen"),"Frozen evidence mismatch")
    require(len(OPEN)==26 and set(OPEN)=={i for i,n in nodes.items() if n["recorded_status"]=="open"},
            "Open statement coverage drift")
    require(set(DECLS)==set(map(str,OPEN)) and all(ns and len(set(ns))==len(ns)
            and all(re.fullmatch(r"PaperIIClean\.[A-Za-z0-9_.]+",n) for n in ns)
            for ns in DECLS.values()), "Missing or invalid declaration targets")
    # Every open entry must invoke a named new theorem in a selected source file.
    extensions={}
    for file in (SUPPORT/"PaperIIClean").glob("ManuscriptStep*.lean"):
        body=file.read_text()
        ns=re.findall(r"^namespace (PaperIIClean\.[A-Za-z0-9_.]+)$",body,re.M)
        require(len(ns)==1, "Expected one fully qualified namespace in "+file.name)
        extensions[file.stem]={ns[0]+"."+n for n in re.findall(r"^theorem (\w+)",body,re.M)}
    assigned=set()
    for key,names in DECLS.items():
        selected=set().union(*(extensions.get(m,set()) for m in MODULES[key]))
        require(bool(selected.intersection(names)), "No added proof selected for "+key)
        assigned.update(selected.intersection(names))
    require(assigned==set().union(*extensions.values()),"Unaudited added theorem")
    frozen=PLAN["statements"]
    require(len(frozen)==56 and all(frozen[str(i)]["label"]==n["label"]
            and re.fullmatch("[a-f0-9]{64}",frozen[str(i)]["sha256"])
            for i,n in nodes.items()),"Manuscript labels or hashes are missing")
    return nodes

def overlay():
    # Only copy missing Lean modules. Never replace current sources, Lake settings or workflows.
    provenance={}
    for p in (PRIOR/"PaperIIClean").rglob("*.lean"):
        dest=p.relative_to(PRIOR)
        require(not p.is_symlink() and p.resolve().is_relative_to(PRIOR.resolve()), "Unsafe path")
        if not dest.exists():
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p,dest)
            provenance[str(dest)]=digest(dest.read_bytes())
    for p in (SUPPORT/"PaperIIClean").glob("*.lean"):
        dest=p.relative_to(SUPPORT)
        require(p.is_file() and not p.is_symlink() and not dest.exists()
                and dest.name.startswith("ManuscriptStep"), "Invalid proof extension "+str(p))
        shutil.copyfile(p,dest)
        provenance[str(dest)]=digest(dest.read_bytes())
    dump(REPORT/"supplemental.json",provenance)

def targets(track):
    ids = list(range(1,57)) if track=="H" else WORKERS[track]
    names={"PaperIIClean."+m for i in ids for m in MODULES[str(i)]}
    if track=="H":
        names.update(re.findall(r"^import (PaperIIClean\.\S+)",Path("PaperIIClean.lean").read_text(),re.M))
    return sorted(names)

def source(m):
    return Path(m.replace(".","/")+".lean")

def execute(cmd,log):
    with (REPORT/log).open("w") as f:
        status=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
    if status:
        print("Failed",cmd[:3],flush=True)
        # Lake may print thousands of successful declarations after the first error.
        seen=set()
        context=0
        with (REPORT/log).open(errors="replace") as stream:
            for line in stream:
                match=re.match(r"error: (PaperIIClean/[^:]+\.lean):",line)
                if match and match[1] not in seen and len(seen)<20:
                    seen.add(match[1])
                    context=9
                if context:
                    print(line.rstrip()[:500],flush=True)
                    context-=1
        subprocess.run(["tail","-n","60",str(REPORT/log)])
    return status

def audit(track):
    nodes=validate()
    require(subprocess.check_output(["git","-C",str(PRIOR),"rev-parse","HEAD"],text=True).strip()==PLAN["prior"],"Wrong supplemental revision")
    require(subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==SHA,"Wrong checkout")
    overlay()
    names=targets(track)
    require(all(source(m).is_file() for m in names),"Missing module source")
    result=dict(track=track,sha=SHA,run=RUN,prior=PLAN["prior"],status="FAIL",ids=WORKERS[track],modules={},scope="Component audit only")
    path=REPORT/"result.json"
    dump(path,result)
    dump(REPORT/"obligations.json",[dict(nodes[i],uploaded_statement=PLAN["statements"][str(i)]) for i in WORKERS[track]])
    if track=="G":
        refs=json.loads((PRIOR/"inventory/BLUEPRINT_TRACKS.json").read_text())["literature"]
        extra={49:"Hensel lifting: completeness, reduction and simple root",50:"Newton polygons: valuations, slopes and multiplicities",52:"Index-two descent: restriction, twist and coefficient field"}
        ledger=[]
        for i in TRACKS["G"]:
            entries=[r for r in refs if i in r["inputs"]]
            require(entries or i in extra,"Unmapped input "+str(i))
            ledger.append(dict(input=nodes[i],literature=entries,additional_check=extra.get(i),
                 consumers=[n["id"] for n in nodes.values() if i in n["explicit_statement_references"]],
                 status="Needs theorem-source and application review"))
        dump(REPORT/"literature.json",ledger)
    if track=="H":
        try:
            self_test()
            result["fixtures"]="PASS"
        except Exception as exc:
            result["fixtures"]="FAIL"
            print("Audit self-test failed:",exc,flush=True)
        dump(path,result)
    print("Track",track,"targets",len(names),flush=True)
    out=Path(".lake/build/lib/lean")
    require(not (out/"PaperIIClean").exists(), "Expected a clean project build")
    build=execute(["lake","build",*["+"+m+":olean" for m in names]],"build.log")
    built=[m for m in names if (out/(m.replace(".","/")+".olean")).is_file()]
    result["missing"]=sorted(set(names)-set(built))
    result["build_exit"]=build
    dump(path,result)
    require(built,"No compiled modules to audit")
    template=Path("StrictAxiomAudit.lean").read_text()
    require(template.count("import PaperIIClean\n")==1,"Unknown audit template")
    auditfile=REPORT/"TrackAudit.lean"
    auditfile.write_text(template.replace("import PaperIIClean\n","".join("import "+m+"\n" for m in built)))
    # Retain the inferred types, including every premise, alongside strict axiom evidence.
    selected=OPEN if track=="H" else ([int(track)] if track.isdecimal() else [])
    requests={str(i):DECLS[str(i)] for i in selected}
    with auditfile.open("a") as handle:
        for i,names_i in requests.items():
            print(f"\n-- Manuscript #{i} {nodes[int(i)]['label']}",file=handle)
            for n in names_i:
                print(f"#check @{n}",file=handle)
    rc=execute(["lake","env","lean",str(auditfile)],"audit.log")
    rows=parse((REPORT/"audit.log").read_text())
    bymod={}
    for r in rows:
        bymod.setdefault(r["module"],[]).append(r)
    passed={r["name"] for r in rows if r["status"]=="PASS"}
    for m in built:
        records=bymod.get(m,[])
        review=m.startswith("PaperIIClean.Certification.Review")
        expected=re.findall(r"^#print axioms ([^\s]+)",source(m).read_text(),re.M) if review else []
        ok=(bool(records) and all(r["status"]=="PASS" for r in records)) if not review else (bool(expected) and set(expected)<=passed)
        evidence=[r for r in rows if r["name"] in expected] if review else records
        result["modules"][m]=dict(ok=ok,rows=len(evidence),digest=digest(json.dumps(evidence,sort_keys=True).encode()))
    table={r["name"]:r for r in rows if r["status"]=="PASS"}
    result["declarations"]={key:[table[n] for n in expected if n in table]
                            for key,expected in requests.items()}
    result["missing_declarations"]=sorted({n for ns in requests.values() for n in ns}-passed)
    dump(REPORT/"declarations.json",result["declarations"])
    result["row_count"]=len(rows)
    result["audit_exit"]=rc
    result["rejected"]=sum(r["status"]!="PASS" for r in rows)
    ok=result.get("fixtures")!="FAIL" and not (build or rc or result["missing_declarations"] or result["missing"] or result["rejected"]) and all(v["ok"] for v in result["modules"].values())
    result["status"]="PASS" if ok else "FAIL"
    dump(path,result)
    print("Missing declarations:",result["missing_declarations"])
    print("Missing:",result["missing"],"Unverified:",[k for k,v in result["modules"].items() if not v["ok"]])
    require(ok, "Incomplete component audit. See reports.")

def collect():
    nodes=validate()
    jobs={}
    for t in WORKERS:
        p=Path("evidence")/("paper-ii-"+t)/"result.json"
        if not p.exists():
            continue
        v=json.loads(p.read_text())
        require((v["sha"],v["prior"],v["run"],v["track"],v["ids"])==(SHA,PLAN["prior"],RUN,t,WORKERS[t]),"Wrong evidence "+t)
        checks={"14":{"Priority14Index":6, "Priority14":6},
                "15":{"Priority15":12, "Prop15InvariantField":6, "Prop15QuotientCharts":5},
                "16":{"Priority16":7}, "17":{"Priority17":7}}
        for mod,count in checks.get(t,{}).items():
            audit=p.parent/(mod+"-audit.txt")
            expected={line.removeprefix("#print axioms ") for line in
                      Path("integration",mod+".lean").read_text().splitlines() if line.startswith("#print axioms ")}
            found=[line[5:].split(":",1)[0] for line in audit.read_text().splitlines()
                   if line.startswith("PASS ")] if audit.is_file() else []
            valid=len(expected)==len(found)==count and set(found)==expected
            v.setdefault("geometry_components",{})[mod]=dict(expected=count,verified=valid)
            if not valid:
                v["status"]="FAIL"
        jobs[t]=v
    lines=["# Paper II proof replay","",f"Revision `{SHA}`. Historical certificates: 17. No automatic promotions.","",
           "|Track|Statement|Worker|Independent evidence|","|---|---|---|---|"]
    ledger=[]
    for t,ids in TRACKS.items():
        for i in ids:
            key=str(i) if i in OPEN else t
            job=jobs.get(key,{})
            mods=["PaperIIClean."+m for m in MODULES[str(i)]]
            first=job.get("modules",{})
            second=jobs.get("H",{}).get("modules",{})
            ok=job.get("status")=="PASS" and all(first.get(m,{}).get("ok") for m in mods)
            replay=ok and jobs.get("H",{}).get("status")=="PASS" and all(first[m]==second.get(m) for m in mods)
            records=job.get("declarations",{}).get(key,[])
            if i in OPEN:
                replay=(replay and [r["name"] for r in records]==DECLS[key] and
                        records==jobs.get("H",{}).get("declarations",{}).get(key))
            node=nodes[i]
            verdict="baseline" if t=="H" else ("match" if replay else "incomplete")
            lines.append(f'|{t}|#{i} `{node["label"]}`|{job.get("status","MISSING")}|{verdict}|')
            ledger.append(dict(node=node,track=t,worker=key,modules=mods,
                 uploaded_statement=PLAN["statements"][str(i)],declarations=records,
                 geometry_components=job.get("geometry_components",{}),
                 component_rows_present=ok,independent_rows_match=replay if t!="H" else None,
                 decision="Review required"))
    dump(REPORT/"open-statements.json",[r for r in ledger if r["node"]["id"] in OPEN])
    priority = [item for item in ledger if item["track"] == "A"]
    require([row["node"]["id"] for row in priority] == [14,15,16,17], "Track A priority drift")
    geomfile=REPORT/"geometry.json"
    geom=json.loads(geomfile.read_text()) if geomfile.exists() else {}
    same=geom.get("head_sha")==PLAN["geometry_commit"] and subprocess.run(
        ["git","diff","--quiet",PLAN["geometry_commit"],SHA,"--","PaperIIClean","integration",
         "lakefile.toml","lake-manifest.json","lean-toolchain",".github/workflows/old-denominator-over-base.yml"]).returncode==0
    geom["source_inputs_match"]=same
    ready = same and geom.get("conclusion") == "success"
    dump(REPORT/"priority-14-17.json", dict(sha=SHA, run=RUN, geometry=geom,
         geometry_run=PLAN["geometry_run"], geometry_replay_passed=ready, items=priority))
    lines.extend(["", "## Priority review for 21/43", "",
                  "Geometry replay " + ("passed on matching inputs" if ready else "pending, failed or unmatched"),
                  "", "|Statement|A/H component match|Manuscript review required|", "|---|---|---|"])
    for row in priority:
        n = row["node"]
        status = "PASS" if row["independent_rows_match"] else "INCOMPLETE"
        obligation = n["remaining_obligation"].replace("|", "&#124;").replace("\\n", " ")
        lines.append(f'|#{n["id"]} `{n["label"]}`|{status}|{obligation}|')
    lines.append("\\nThe obligations above are from the frozen blueprint. No certification changes are inferred.")
    lines.append("\nSeparate geometry run: "+str(geom.get("conclusion") or geom.get("status","unknown"))+
                 ". Geometry inputs match: "+str(same)+".")
    lines.extend(["","H rebuilds the root modules and all selected candidates. A–G are compared with H.",
                  "A matching audit checks Lean declarations and axioms only. Review the manuscript clauses and cited inputs separately.",
                  f'Geometry evidence to review separately: [Run {PLAN["geometry_run"]}](https://github.com/{os.environ.get("GITHUB_REPOSITORY","")}/actions/runs/{PLAN["geometry_run"]}).'])
    dump(REPORT/"ledger.json",dict(sha=SHA,prior=PLAN["prior"],run=RUN,geometry=geom,items=ledger))
    summary="\n".join(lines)+"\n"
    (REPORT/"summary.md").write_text(summary)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as f: f.write(summary)
    print(summary)
    require(set(jobs)==set(WORKERS) and all(j["status"]=="PASS" for j in jobs.values()),"One or more tracks failed or are missing")
    require(all(l["independent_rows_match"] is not False for l in ledger),"Replay mismatch")

if __name__=="__main__":
    REPORT.mkdir(exist_ok=True)
    arg=sys.argv[1]
    if arg=="collect": collect()
    elif arg=="plan":
        validate()
        for t in WORKERS:
            names=targets(t)
            require(all(source(m).exists() or (PRIOR/source(m)).exists() or (SUPPORT/source(m)).is_file() for m in names),"Missing target "+t)
            print(t,len(WORKERS[t]),len(names))
    else: audit(arg)
