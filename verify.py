"""Rebuild the independent Lean files after lake update and lake exe cache get."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import hashlib

root = Path(__file__).resolve().parent
src = root / "Lean"
os.chdir(root)
sources = {p.stem: p for p in src.glob("*.lean")}
env = os.environ.copy()
env["LEAN_PATH"] = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
checked = set()
active = set()

def build(name):
    if name in checked:
        return
    if name in active:
        raise RuntimeError(f"Cycle involving {name}")
    active.add(name)
    path = sources[name]
    body = path.read_text(encoding="utf-8-sig")
    for dep in re.findall(r"(?m)^import\s+([\w.]+)", body):
        if dep in sources:
            build(dep)
    if re.search(r"(?m)^\s*(axiom|unsafe|opaque)\b|\b(sorry|admit|native_decide|ofReduceBool)\b", body):
        raise RuntimeError(f"Please review proof escapes in {name}")
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name, flush=True)
    res = subprocess.run(["lean", "-j2", "-R", str(src), "-o", str(dest / (name + ".olean")), str(path)],
                         env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    print(res.stdout, end="", flush=True)
    if res.returncode or "sorryAx" in res.stdout or "ofReduceBool" in res.stdout:
        raise SystemExit(f"Verification failed in {name}")
    active.remove(name)
    checked.add(name)

with TemporaryDirectory() as out:
    dest = Path(out)
    env["LEAN_PATH"] = str(dest) + os.pathsep + env["LEAN_PATH"]
    subprocess.run(["lean", "--version"], check=True)
    for key in sorted(sources):
        build(key)
    print("Verified", len(checked), "modules.")
