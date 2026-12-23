"""Delta checkpoints against the exact pinned Run 19 seed.

No Lean theorem is certified by a restored file. The final job replays Lake
with --rehash and then runs the existing exact-source strict axiom audit.
"""
import hashlib
import json
import pathlib
import sys
import tarfile

ROOT = pathlib.Path.cwd()
BUILDS = (".lake/packages/Stacks/.lake/build", ".lake/packages/Mordell/.lake/build")
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
SEED = "duality_compact_iso-partial-47462804507-1"


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def pins():
    return {name: sha(ROOT / name) for name in PIN_FILES}


def inventory():
    result = {}
    for prefix in BUILDS:
        for p in sorted((ROOT / prefix).rglob("*")):
            if p.is_file() and not p.is_symlink():
                result[p.relative_to(ROOT).as_posix()] = sha(p)
    return result


def read_json(p):
    return json.loads(pathlib.Path(p).read_text(encoding="utf-8"))


def write_json(p, obj):
    p = pathlib.Path(p)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")), encoding="utf-8")


def base_manifest(p):
    data = read_json(p)
    if data["pins"] != pins() or data["seed"] != SEED:
        raise SystemExit("Incompatible checkpoint pins or seed")
    return data


def capture(p, mode=None):
    if mode not in (None, "--allow-empty"):
        raise SystemExit("Unknown capture option: " + str(mode))
    files = inventory()
    if not files:
        if mode != "--allow-empty":
            raise SystemExit("No external files restored: refusing a cold build")
        print("Empty pinned baseline explicitly permitted for Stage 4 recovery; mandatory Lake rehash and audits still required.")
    write_json(p, {"seed": SEED, "pins": pins(), "files": files})
    print("Baseline files:", len(files))


def pack(base, folder):
    baseline = base_manifest(base)
    folder = pathlib.Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    current = inventory()
    changed = {k: v for k, v in current.items() if baseline["files"].get(k) != v}
    archive = folder / "delta.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=1) as t:
        for name in sorted(changed):
            t.add(ROOT / name, arcname=name, recursive=False)
    write_json(folder / "manifest.json", {
        "seed": SEED, "pins": pins(), "base_sha256": sha(base),
        "archive_sha256": sha(archive), "files": changed,
    })
    print("Delta files:", len(changed), "bytes:", archive.stat().st_size)


def restore(base, folder, salvage=False):
    if not salvage:
        base_manifest(base)
    folder = pathlib.Path(folder)
    info = read_json(folder / "manifest.json")
    archive = folder / "delta.tar.gz"
    if (info["pins"] != pins() or info["seed"] != SEED or
            (not salvage and info["base_sha256"] != sha(base)) or info["archive_sha256"] != sha(archive)):
        raise SystemExit("Delta provenance or integrity mismatch")
    with tarfile.open(archive, "r:gz") as t:
        members = t.getmembers()
        names = [m.name for m in members]
        if len(set(names)) != len(names) or set(names) != set(info["files"]):
            raise SystemExit("Archive inventory mismatch")
        for m in members:
            path = pathlib.PurePosixPath(m.name)
            if (not m.isfile() or path.is_absolute() or ".." in path.parts or
                    not any(m.name.startswith(prefix + "/") for prefix in BUILDS)):
                raise SystemExit("Unsafe archive member: " + m.name)
        t.extractall(ROOT, members=members, filter="data")
    for name, expected in info["files"].items():
        if sha(ROOT / name) != expected:
            raise SystemExit("Extracted file hash mismatch: " + name)
    print("Recovered pinned delta (seed missing; replay required):" if salvage else "Restored validated delta:", folder, len(info["files"]), "files")


def checkpoint_pairs(folder):
    # Only restore checksummed artifacts; this is NOT restoration of the old seed.
    # Missing dependencies are rebuilt and Lake rehashes all selected targets.
    folder = pathlib.Path(folder)
    # upload-artifact preserves the common-root subdirectory when reports
    # and the delta directory are uploaded together. Accept exactly one
    # manifest/archive pair, then retain all original integrity checks.
    candidates = sorted(p.parent for p in folder.rglob("manifest.json")
                        if p.is_file() and not p.is_symlink()
                        and (p.parent / "delta.tar.gz").is_file()
                        and not (p.parent / "delta.tar.gz").is_symlink())
    return candidates


def recover(folder):
    candidates = checkpoint_pairs(folder)
    if len(candidates) != 1:
        raise SystemExit(f"Expected one checkpoint manifest/archive pair in {folder}, found {len(candidates)}")
    restore(None, candidates[0], salvage=True)


def recover_run(run):
    """Try fresh downloads of the exact run. Only transport failure is retryable."""
    import subprocess
    import tempfile
    if not run.isdecimal():
        raise SystemExit("Invalid workflow run ID")
    for attempt in range(1, 4):
        with tempfile.TemporaryDirectory(dir=ROOT, prefix="stage4-download-") as folder:
            print(f"Fetching Stage 4 checkpoint from run {run}, attempt {attempt}", flush=True)
            result = subprocess.run(["gh", "run", "download", run, "--name",
                                     "old-map-external-delta", "--dir", folder])
            if result.returncode or not checkpoint_pairs(folder):
                print("::warning::Checkpoint download failed or incomplete", flush=True)
                continue
            # Multiple pairs, incompatible pins or bad hashes are fatal.
            recover(folder)
            return
    raise SystemExit("No complete Stage 4 checkpoint after three downloads")


if __name__ == "__main__":
    command, *args = sys.argv[1:]
    {"capture": capture, "pack": pack, "restore": restore, "recover": recover, "recover-run": recover_run}[command](*args)
