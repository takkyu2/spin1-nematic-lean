"""Optional reproduction of the Gram pages directly from the committed Lean patch files.

Run from the repository root with Python 3.12, NumPy, and SciPy. With no argument,
this script regenerates all Atlas*.lean and Data*Page*.lean files in memory and
compares them byte-for-byte against the committed files. Pass a new directory path
to write the reconstructed files there instead. Cholesky rounding may depend on
the local BLAS implementation; these computations supply no premises to the proof,
which is verified solely by the Lean kernel checks.
"""

from pathlib import Path
from functools import lru_cache
import itertools as it
import os
import re
import sys

for key in (
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "BLIS_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[key] = "1"
import numpy as np
from scipy import sparse as sp
from scipy import linalg as la

root = Path(__file__).resolve().parents[1] / "Nematic"
if len(sys.argv) > 2:
    raise SystemExit("usage: python3 scripts/pages.py [new-directory]")
out = Path(sys.argv[1]) if len(sys.argv) == 2 else None
if out is not None:
    out.mkdir()


def record(filename, text):
    by = text.encode("utf-8")
    if out is None:
        if (root / filename).read_bytes() != by:
            raise ValueError(
                f"Candidate differs at {filename}. Check your BLAS or save to a new folder."
            )
    else:
        with (out / filename).open("xb") as f:
            f.write(by)
    print(filename, len(by), flush=True)


def read_patch(name):
    patch = (root / ("Patch" + name.capitalize() + ".lean")).read_text(encoding="utf-8")
    sites = [
        (int(x), int(y))
        for x, y in re.findall(r"\((\d+),(\d+)\)", patch.split("def sites")[1].split("inj'")[0])
    ]
    placements = {}
    for i, s in re.findall(r"def site(\d+) : Four .*?\n  toFun i := (.*?)\n", patch):
        placements[int(i)] = [int(j) for j in re.findall(r"(?:then |else )(\d+)\b", s)]
    assert all(len(v) == 4 for v in placements.values())
    raw = []
    files = re.findall(r"public import Nematic\.((?:Table\w+|TailHead))\n", patch)
    for file in files:
        text = (root / (file + ".lean")).read_text(encoding="utf-8")
        for k, block in re.findall(
            "def " + name + r"(\d+) : Block where\n  ops := \[(.*?)\n  data s", text, re.S
        ):
            z = placements.pop(int(k))
            terms = re.findall(r"⟨(-?\d+),\[(.*?)\],", block)
            assert len(terms) == block.count("⟨")
            for coef, s in terms:
                word = [
                    ("P" if c == "true" else "T", z[int(x)], z[int(y)])
                    for c, x, y in re.findall(r"\((true|false),(\d),(\d)\)", s)
                ]
                assert len(word) == s.count("(")
                raw.append((word, int(coef)))
    assert raw and not placements
    return {"sites": sites, "raw": raw}


def specs(input):
    n = len(input["sites"])
    sites = list(map(tuple, input["sites"]))
    w, h = map(max, zip(*sites))

    def indices(f):
        return [sites.index(f(x, y)) for x, y in sites]

    X = (
        indices(lambda x, y: (w - x, y))
        if all((w - x, y) in sites for x, y in sites)
        else list(range(n))
    )
    Y = indices(lambda x, y: (x, h - y))
    Z = indices(lambda x, y: (y, x)) if w == h else list(range(n))
    return X, Y, Z


def base3(n):
    p = 3 ** np.arange(n)
    u = np.arange(3**n)
    a = u[:, None] // p % 3
    ix = u[a.sum(1) == n]
    return p, ix, a[ix]


def arithmetic(patch):
    n = len(patch["sites"])
    p, ix, d = base3(n)
    N = len(ix)
    X, Y, Z = specs(patch)
    eye = sp.eye(N, format="csr", dtype=np.int64)

    @lru_cache(None)
    def link(g, x, y):
        if g == "T":
            return eye[np.searchsorted(ix, ix + (d[:, x] - d[:, y]) * (p[y] - p[x]))]
        j = np.flatnonzero(d[:, x] + d[:, y] == 2)
        t = ix[j, None] + (p[x] - p[y]) * (np.arange(3)[None, :] - d[j, x, None])
        return sp.csr_matrix(
            (np.ones(t.size, dtype=np.int64), (j.repeat(3), np.searchsorted(ix, t.ravel()))),
            shape=(N, N),
        )

    rr = []
    cc = []
    vv = []
    for word, v in patch["raw"]:
        m = eye
        for k, x, y in word:
            m = m @ link(k, x, y)
        m = m.tocoo()
        rr.append(m.row)
        cc.append(m.col)
        vv.append(m.data * v)
    A = sp.csr_matrix((np.concatenate(vv), (np.concatenate(rr), np.concatenate(cc))), shape=(N, N))
    A = A + A.T
    den = 2
    perms = []
    for g in [Z, X, Y]:
        j = np.searchsorted(ix, d[:, g] @ p)
        if g != list(range(n)):
            A = A + A[j, :][:, j]
            den *= 2
    for g in [X, Y]:
        if g != list(range(n)):
            perms.append(np.searchsorted(ix, d[:, g] @ p))
    perms.append(np.arange(N - 1, -1, -1))
    assert all((A - A[g, :][:, g]).nnz == 0 for g in perms)
    return A.tocsr(), den, p, ix, d, perms


scale = 60000000000000
bounds = [531790, 31627, 193983, 444335, 438865]
names = ["tail", "square", "fork", "rect", "star"]
patches = [read_patch(name) for name in names]


def sector(k):
    # Work at total spin projection zero, then take stabilizer-compatible parities.
    A, den, p, ix, d, perms = arithmetic(patches[k])
    n = len(p)
    s = int(scale * den * bounds[k] // 1000000)
    assert scale * den * bounds[k] == s * 1000000
    N = len(ix)
    full = np.arange(N)
    maps = []
    for mask in it.product((0, 1), repeat=len(perms)):
        g = full
        for f, u in zip(perms, mask):
            if u:
                g = g[f]
        maps.append(g)
    maps = np.asarray(maps)
    leader = maps.min(axis=0)
    reps = full[leader == full]
    which = np.searchsorted(reps, leader)
    mul = np.bincount(which)
    m = len(reps)
    h = len(maps)
    tag = maps.argmin(axis=0)
    slot = np.zeros(3**n, dtype=np.int64)
    slot[ix] = 1 + (which << 3) + tag
    sectors = []
    for sig in range(h):
        parity = np.array([(-1) ** ((sig & mask).bit_count()) for mask in range(h)])
        c = parity[tag]
        bad = (maps[:, reps] == reps[None, :]) & (parity[:, None] < 0)
        fix = bad.argmax(0)
        valid = fix == 0
        P = sp.csr_matrix((c, (full, which)), shape=(N, m))
        raw = (A[reps, :] @ P).toarray()
        R = raw * mul[:, None] * valid[:, None] * valid[None, :]
        assert np.array_equal(R, R.T)
        H = R + np.diag(s * mul)
        sectors.append((fix, raw, H))
    return n, m, h, s, ix[reps], mul, slot, sectors


def literal(xs, w, center):
    q = sum((int(x) + center) << (i * w) for i, x in enumerate(xs))
    return limb(q)


def limb(x):
    width = 8192
    if x < 1 << width:
        return hex(x)
    return "(" + hex(x % (1 << width)) + " + (" + limb(x >> width) + " <<< 8192))"


def rowData(m, r, weights):
    # Reserve m times the entrywise error budget on the diagonal before rounding.
    tolerance = {858: 38000000, 433: 26000000, 454: 46000000}.get(m, 60000000)
    fix, R, H = r
    L = np.rint(la.cholesky(H.astype(float) - np.eye(m) * tolerance * m, lower=True)).astype(
        np.int64
    )
    assert np.max(np.abs(L)) < (1 << 26) and np.max(np.abs(R)) < (1 << 55)
    assert np.max(np.abs(L @ L.T - H + np.eye(m, dtype=np.int64) * tolerance * m)) <= tolerance
    return [
        (
            literal(x, 56, 1 << 55),
            literal(list(L[i, : i + 1]) + [0] * (-i - 1 & 63), 27, 1 << 26),
            int(weights[i]),
            int(fix[i]),
        )
        for i, x in enumerate(R)
    ]


def piece(rows, lo=0, depth=0):
    if len(rows) == 1:
        if type(rows[0]) is str:
            return rows[0] + " i"
        a, b, c, d = rows[0]
        return "⟨" + a + ", " + b + ", " + str(c) + ", " + str(d) + "⟩"
    h = len(rows) // 2
    return (
        "(if i < "
        + str(lo + h)
        + " then\n  "
        + piece(rows[:h], lo, depth + 1)
        + " else\n  "
        + piece(rows[h:], lo + h, depth + 1)
        + ")"
    )


def pageCode(name, rows):
    z = """module

public import Nematic.GramKernel

/-!
# Folded action rows, lower triangular factors and orbit weights
-/

@[expose] public section
namespace Nematic.Gram.Catalog

set_option maxHeartbeats 0
set_option maxRecDepth 8000

"""
    per = 16
    keys = []
    for start in range(0, len(rows), per):
        key = name + "_" + str(start // per)
        z += (
            "def "
            + key
            + " ("
            + ("_i" if len(rows) - start == 1 else "i")
            + " : Nat) : Payload :=\n  "
            + piece(rows[start : start + per], start)
            + "\n\n"
        )
        keys.append(key)
    z += (
        "def "
        + name
        + " (i : Nat) : Payload :=\n  "
        + piece(keys).replace("i < ", "i / 16 < ")
        + "\n\nend Nematic.Gram.Catalog\n"
    )
    return z


def pageName(k, a):
    return names[k] + "Page" + str(a)


def pageModule(k, a):
    return "Data" + pageName(k, a).capitalize().replace("page", "Page")


def branch(arr, start=0, expr="s", indent="  "):
    if len(arr) == 1:
        return str(arr[0])
    m = len(arr) // 2
    return (
        "(if "
        + expr
        + " < "
        + str(start + m)
        + " then\n"
        + indent
        + "  "
        + branch(arr[:m], start, expr, indent + "  ")
        + " else\n"
        + indent
        + "  "
        + branch(arr[m:], start + m, expr, indent + "  ")
        + ")"
    )


def packIndex(ix):
    assert max(ix) < 1 << 16 and min(ix) >= 0
    return [
        hex(sum((int(v) << (16 * t)) for t, v in enumerate(ix[i : i + 128])))
        for i in range(0, len(ix), 128)
    ]


def catalog(k, m, h, reps, slot):
    patch = names[k].capitalize()
    imports = ["ScoreRows", "Patch" + patch] + ["Data" + patch + "Page" + str(i) for i in range(h)]
    txt = "module\n\n" + "".join("public import Nematic." + v + "\n" for v in imports)
    txt += """
/-! Orbit representatives, assignment and parity pages for the %s patch. -/

@[expose] public section
noncomputable section

namespace Nematic.Tile.Patches.%s
open Gram

""" % (
        names[k],
        patch,
    )
    for label, arr in [("leaders", reps), ("slots", slot)]:
        v = packIndex(arr)
        txt += "def " + label + " (s : ℕ) :=\n"
        if len(v) > 1:
            txt += "  let i := s >>> 7\n"
        txt += "  let p := " + branch(v, expr="i", indent="  ") + "\n"
        txt += "  (p >>> (16 * (s &&& 127))) &&& 65535\n\n"
    txt += "def atlas : Atlas := ⟨" + str(m) + ",leaders,slots⟩\n\n"
    txt += (
        "def book (i : ℕ) : Page :=\n  "
        + branch(["Gram.Catalog." + names[k] + "Page" + str(i) for i in range(h)], expr="i")
        + "\n"
    )
    txt += "\nend Nematic.Tile.Patches." + patch + "\n"
    record("Atlas" + patch + ".lean", txt)


for k in range(len(names)):
    n, m, h, s, r, mul, slot, sectors = sector(k)
    print(names[k], "sites", n, "orbits", m, "parities", h, "shift", s, flush=True)
    catalog(k, m, h, r, slot)
    for sig in range(h):
        name = pageName(k, sig)
        text = pageCode(name, rowData(m, sectors[sig], mul))
        record(pageModule(k, sig) + ".lean", text)
