#!/usr/bin/env python3
"""Download the Mathlib imports of this project."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:(?:private|public)\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


def mathlib_imports():
    mods = set()
    for p in ROOT.glob("EffectiveBGT/*.lean"):
        for name in IMPORT.findall(p.read_text()):
            if name.startswith("Mathlib."):
                mods.add(name)
    return sorted(mods)


if __name__ == "__main__":
    subprocess.run(["lake", "env", "true"], cwd=ROOT, check=True)
    subprocess.run(["lake", "exe", "cache", "get", *mathlib_imports()], cwd=ROOT, check=True)
