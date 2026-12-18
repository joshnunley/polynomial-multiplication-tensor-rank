"""Replay the binary 5-by-7 calculation. A full run regenerates every key."""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve().parent
CUTS = (3, 4, 9)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def compile_to(folder, name):
    binary = folder / name
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                    HERE / (name+".cpp"), "-o", binary], check=True)
    return binary


def upper(xs):
    require(len(xs) == 18, "upper length")
    for row in xs:
        require(len(row) == 3 and all(type(x) is int and 0 < x < 2**n
                                      for x, n in zip(row, (5, 7, 11))), "upper term")
    for i in range(5):
        for j in range(7):
            z = 0
            for u, v, w in xs:
                if ((u >> i) & (v >> j) & 1):
                    z ^= w
            require(z == 1 << (i+j), "upper coefficient")


def coverage(expected, actual):
    require(actual and actual == expected, "catalogue disagrees with regenerated coverage")


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("undetected corruption")


def run(folder, catalogue, full, reference=False):
    xs = json.loads((HERE / "eleven-products.json").read_text())["2,5"]
    upper(xs)
    xs[0][2] ^= 1
    reject(upper, xs)
    keys = catalogue.read_bytes()
    require(keys and keys.endswith(b"\n"), "missing data")
    lift = compile_to(folder, "hyperplane_lifts")
    if full:
        cover = compile_to(folder, "hyperplane_cover" if reference else "flats")
    rows = keys.splitlines(keepends=True)
    parts = [[row for row in rows if row.startswith(f"{q} ".encode())] for q in CUTS]
    require(all(parts) and rows == sum(parts, []), "missing or unrecognized cut")
    count = 0
    for q, lines in zip(CUTS, parts):
        chunk = b"".join(lines)
        if full:
            t = monotonic()
            data = subprocess.check_output([cover, str(q)])
            coverage(chunk, data)
            reject(coverage, chunk[len(lines[0]):], data)
            reject(coverage, lines[0]+chunk, data)
            print(f"cut {q} regenerated {len(lines)} keys in {monotonic()-t:.2f}s", flush=True)
        sample = lines[0].split()
        bad = (b" ".join([sample[0]] + [sample[1]]*5)+b"\n")
        require(subprocess.run([lift], input=bad, capture_output=True).returncode == 2,
                "accepted dependent key")
        control = subprocess.check_output([lift, "--control"], input=lines[0])
        require(control.endswith(b" control\n"), "positive control")
        t = monotonic()
        out = subprocess.check_output([lift], input=chunk)
        m = re.fullmatch(rb"spaces=(\d+) bases=(\d+) drops=0 lifts=0\n", out)
        require(m and int(m[1]) == len(lines) and int(m[2]) >= len(lines), "incomplete lift run")
        count += int(m[2])
        print(f"cut {q} {out.decode().strip()} in {monotonic()-t:.2f}s", flush=True)
    print(f"tested {count} projected bases and the 18-term identity")
    if full:
        print("coverage regenerated, binary 5-by-7 minimum 18 (finite computation)")
    else:
        print("lifts only, catalogue completeness unchecked")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--catalogue", type=Path, default=HERE / "five-seven-cuts.txt")
    ap.add_argument("--lifts-only", action="store_true",
                    help="short partial test, cannot establish the lower bound")
    ap.add_argument("--reference", action="store_true",
                    help="use the specialized v0.1.0 coverage program")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="cut-check-") as folder:
        run(Path(folder), args.catalogue, not args.lifts_only, args.reference)
