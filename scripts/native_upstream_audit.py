"""Native upstream proof probes, fail closed. No manuscript certification."""
import json, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[1]
stage = sys.argv[1]
spec = json.loads((root / "integration/native-upstream-targets.json").read_text())[stage]
up = root / "upstream"
out = root / "reports"
out.mkdir(exist_ok=True)
def run(args):
    return subprocess.check_output(args, cwd=up, text=True).strip()
assert run(["git", "rev-parse", "HEAD"]) == spec["rev"]
assert (up / "lean-toolchain").read_text().strip() == spec["toolchain"]
manifest = json.loads((up / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert pins["mathlib"] == spec["mathlib"]
if spec["stacks"]:
    assert pins["Stacks"] == spec["stacks"]
source = "import " + spec["module"] + "\n"
bridge = root / "integration" / (stage + ".lean")
if bridge.exists():
    source = bridge.read_text()
source += "\n" + "\n".join("#print axioms " + n for n in spec["declarations"]) + "\n"
probe = up / "PaperIINativeProbe.lean"
probe.write_text(source)
log = out / "native-axioms.log"
p = subprocess.run(["lake", "env", "lean", str(probe)], cwd=up, stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT, text=True)
log.write_text(p.stdout)
print(p.stdout, flush=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = []
for name in spec["declarations"]:
    esc = re.escape(name)
    m = re.search(r"'" + esc + r"' depends on axioms:\s*\[([^\]]*)\]", p.stdout)
    none = re.search(r"'" + esc + r"' does not depend on any axioms", p.stdout)
    axioms = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else []
    ok = bool(m or none) and set(axioms) <= allowed and p.returncode == 0
    rows.append({"declaration": name, "axioms": axioms, "status": "PASS" if ok else "FAIL"})
result = {"stage": stage, "upstream": spec["repo"], "commit": spec["rev"],
          "toolchain": spec["toolchain"], "mathlib": spec["mathlib"], "stacks": spec["stacks"],
          "scope": "native pinned upstream and candidate bridge only; not manuscript certification",
          "rows": rows, "status": "PASS" if all(x["status"] == "PASS" for x in rows) else "FAIL"}
(out / "native-audit.json").write_text(json.dumps(result, indent=2) + "\n")
if result["status"] != "PASS":
    raise SystemExit("Native axiom audit failed")
