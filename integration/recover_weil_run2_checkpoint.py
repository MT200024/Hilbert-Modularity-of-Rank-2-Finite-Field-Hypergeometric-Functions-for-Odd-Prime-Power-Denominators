"""Recover the incomplete-packaging Run #2 Weil artifact by its GitHub ZIP digest.

The original tar command exited nonzero because an optional build directory
was absent. The ZIP digest authenticates the exact uploaded bytes; gzip, tar
inventory and path checks distinguish a usable partial checkpoint from damage.
A recovered checkpoint is never a theorem certificate.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
import tempfile
import zipfile

ARTIFACT = 16123464187
DIGEST = "b392024185066499c1108c9627f717b4681dd25b8c06ed3033fff0793ad85eab"
ROOTS = (".lake/build", ".lake/packages/Stacks/.lake/build")
WEIL = "27cdb2049be62ee2911429b47f54774078450e32"
STACKS = "012108f61d7f92a6ffc35ec3f263b6da5d438125"
MATHLIB = "16edf57de7933555826307a3d81b4391a3657a09"


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--restore", type=Path)
    p.add_argument("--report", type=Path, required=True)
    args = p.parse_args()
    if args.restore:
        target = args.restore.resolve()
        if (git_head(target) != WEIL or
            git_head(target / ".lake/packages/Stacks") != STACKS or
            git_head(target / ".lake/packages/mathlib") != MATHLIB or
            (target / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.34.0-rc2"):
            raise SystemExit("Pinned source revisions mismatch")
    with tempfile.TemporaryDirectory(prefix="weil-verified-", dir=os.environ.get("RUNNER_TEMP")) as tmp:
        temp = Path(tmp)
        archive_zip = temp / "artifact.zip"
        tar_path = temp / "compiled.tar.gz"
        repo = os.environ["GITHUB_REPOSITORY"]
        api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
        token = os.environ["GH_TOKEN"]
        url = f"{api}/repos/{repo}/actions/artifacts/{ARTIFACT}/zip"
        subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                        "--retry", "3", "-H", f"Authorization: Bearer {token}",
                        "-H", "Accept: application/vnd.github+json",
                        "--output", str(archive_zip), url], check=True)
        if sha(archive_zip) != DIGEST:
            raise SystemExit("GitHub artifact ZIP digest mismatch")
        print("Original GitHub ZIP digest verified", flush=True)
        with zipfile.ZipFile(archive_zip) as z:
            members = [i for i in z.infolist() if not i.is_dir()]
            names = [i.filename for i in members]
            if len(set(names)) != len(names):
                raise SystemExit("Duplicate ZIP members")
            candidates = [i for i in members if i.filename == "compiled.tar.gz"]
            if len(candidates) != 1:
                raise SystemExit("Expected one root compiled.tar.gz")
            if any(n not in ("compiled.tar.gz", "compiled.sha256", "roots.txt") for n in names):
                raise SystemExit("Unexpected ZIP inventory")
            with z.open(candidates[0]) as src, tar_path.open("wb") as dst:
                shutil.copyfileobj(src, dst, 1024 * 1024)
            inner = sha(tar_path)
            if "compiled.sha256" in names:
                if z.read("compiled.sha256").decode().split()[0] != inner:
                    raise SystemExit("Existing internal checksum mismatch")
        archive_zip.unlink()
        subprocess.run(["gzip", "-t", str(tar_path)], check=True)
        with tarfile.open(tar_path, "r:gz") as t:
            members = t.getmembers()
            seen = set()
            files = 0
            total = 0
            for m in members:
                path = PurePosixPath(m.name)
                name = path.as_posix()
                if (path.is_absolute() or ".." in path.parts or name in seen or
                    not any(name == root or name.startswith(root + "/") for root in ROOTS) or
                    not (m.isfile() or m.isdir())):
                    raise SystemExit("Unsafe or duplicate tar member: " + m.name)
                seen.add(name)
                if m.isfile():
                    files += 1
                    total += m.size
            if not files:
                raise SystemExit("Empty compiled checkpoint")
            if args.restore:
                # Python data filter also checks destination paths against symlink escapes.
                t.extractall(target, members=members, filter="data")
        report = {"artifact_id": ARTIFACT, "github_zip_sha256": DIGEST,
                  "compiled_tar_sha256": inner, "gzip_and_inventory_valid": True,
                  "files": files, "uncompressed_file_bytes": total,
                  "restored": bool(args.restore), "certifies_theorems": False}
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report, indent=2), flush=True)
        # TemporaryDirectory removes compressed copies only after validation/extraction.


if __name__ == "__main__":
    main()
