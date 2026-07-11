#!/usr/bin/env python3
"""Memory-lean, hashed BFS to push GF geodesic-growth numerics further.

Elements are identified by a 128-bit rolling hash (two independent uint64
polynomial hashes) computed vectorially over the level-L permutation. The
visited set stores only these 128-bit keys (as Python ints), not the 4 KB
permutation arrays, so memory is dominated by the frontier matrix.

Collision probability with 128-bit keys over < 1e8 elements is ~1e-24: safe
for gathering evidence (not a formal proof).
"""
import sys, time
import numpy as np
from gf_geodesic_explore import build_perms

RNG = np.random.default_rng(12345)

def make_hashers(N):
    # two independent random bases per column, uint64 arithmetic (wraps mod 2^64)
    P1 = RNG.integers(1, 2**63, size=N, dtype=np.uint64) | np.uint64(1)
    P2 = RNG.integers(1, 2**63, size=N, dtype=np.uint64) | np.uint64(1)
    def keys(mat):  # mat: (m,N) uint16  ->  list of 128-bit python ints
        m = mat.astype(np.uint64)
        h1 = (m * P1).sum(axis=1, dtype=np.uint64)
        h2 = (m * P2).sum(axis=1, dtype=np.uint64)
        h1l = h1.tolist(); h2l = h2.tolist()
        return [(a << 64) | b for a, b in zip(h1l, h2l)]
    return keys

def bfs_lean(gens, ident, keyfn, max_radius, max_vertices, time_budget):
    t0 = time.time()
    N = len(ident)
    ident_key = keyfn(ident.reshape(1, N))[0]
    visited = {ident_key}
    frontier_arr = ident.reshape(1, N).copy()
    frontier_paths = np.array([1], dtype=object)  # python ints (paths get huge)
    frontier_keys = [ident_key]
    geo = [1]; sph = [1]; maxmult = [1]
    for n in range(1, max_radius + 1):
        new_level = {}           # key -> pathcount (python int)
        new_arr_rows = {}        # key -> row index into a collected array list
        collected = []           # list of arrays for new keys
        for s in gens:
            nbr = frontier_arr[:, s]           # (m,N) neighbor permutations
            nbr_keys = keyfn(nbr)
            fp = frontier_paths
            for i, k in enumerate(nbr_keys):
                if k in visited:
                    continue
                pc = fp[i]
                if k in new_level:
                    new_level[k] += pc
                else:
                    new_level[k] = pc
                    new_arr_rows[k] = len(collected)
                    collected.append(nbr[i])
        if not new_level:
            break
        # commit
        geo.append(sum(new_level.values()))
        sph.append(len(new_level))
        maxmult.append(max(new_level.values()))
        gr = geo[n]/geo[n-1] if geo[n-1] else float('nan')
        sr = sph[n]/sph[n-1] if sph[n-1] else float('nan')
        print(f"  n={n:>2} sph={sph[n]:>11} geo={geo[n]:>15} avgmult={geo[n]/sph[n]:>8.3f}"
              f" geo_r={gr:>6.3f} sph_r={sr:>6.3f} gap={gr-sr:>6.3f} t={time.time()-t0:>5.0f}s",
              flush=True)
        for k in new_level:
            visited.add(k)
        # build next frontier
        keys_order = list(new_level.keys())
        frontier_arr = np.stack([collected[new_arr_rows[k]] for k in keys_order])
        frontier_paths = np.array([new_level[k] for k in keys_order], dtype=object)
        frontier_keys = keys_order
        elapsed = time.time() - t0
        if len(visited) > max_vertices or elapsed > time_budget:
            return geo, sph, maxmult, n, len(visited), elapsed, True
    return geo, sph, maxmult, len(geo)-1, len(visited), time.time()-t0, False

def report(label, geo, sph, maxmult, reached, nv, elapsed, capped):
    print(f"\n### {label} | vertices={nv} reached={reached} time={elapsed:.0f}s capped={capped} ###")
    print(f"{'n':>3} {'sphere':>11} {'geo(n)':>14} {'avgmult':>9} {'maxmult':>9} {'geo_r':>7} {'sph_r':>7} {'gap':>6}")
    for n in range(len(geo)):
        gr = geo[n]/geo[n-1] if n>0 and geo[n-1] else float('nan')
        sr = sph[n]/sph[n-1] if n>0 and sph[n-1] else float('nan')
        am = geo[n]/sph[n] if sph[n] else float('nan')
        gap = gr - sr
        print(f"{n:>3} {sph[n]:>11} {geo[n]:>14} {am:>9.3f} {maxmult[n]:>9} {gr:>7.3f} {sr:>7.3f} {gap:>6.3f}")

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "standard"
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    maxrad = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    maxv = int(sys.argv[4]) if len(sys.argv) > 4 else 6_000_000
    tbud = float(sys.argv[5]) if len(sys.argv) > 5 else 240.0
    N, dt, ident, t, z = build_perms(L)
    keyfn = make_hashers(N)
    if which == "standard":
        gens = [t, t[t], z, z[z]]; label = f"standard S (L={L})"
    else:
        x = t[z]; gens = [t, t[t], z, z[z], x, x[x]]; label = f"S' = S+{{tz,(tz)^2}} (L={L})"
    geo, sph, mm, reached, nv, el, capped = bfs_lean(gens, ident, keyfn, maxrad, maxv, tbud)
    report(label, geo, sph, mm, reached, nv, el, capped)

if __name__ == "__main__":
    main()
