#!/usr/bin/env python3
"""Follow-up analysis: where do GF geodesic multiplicities come from, and do
alternative generating sets change the geodesic growth rate?

Reuses the level-L permutation model of GF from gf_geodesic_explore.py.
"""
import numpy as np
from gf_geodesic_explore import build_perms

def bfs_full(gens, ident, max_radius, max_vertices=1500000):
    dist = {ident.tobytes(): 0}
    paths = {ident.tobytes(): 1}
    frontier = [ident]
    geo = [1]; sph = [1]; maxmult = [1]
    for n in range(1, max_radius + 1):
        next_paths = {}; next_arrays = {}
        for g in frontier:
            gp = paths[g.tobytes()]
            for s in gens:
                h = g[s]; hb = h.tobytes()
                if hb in dist:
                    if dist[hb] == n:
                        next_paths[hb] = next_paths.get(hb, 0) + gp
                else:
                    next_paths[hb] = next_paths.get(hb, 0) + gp
                    next_arrays[hb] = h
        for hb, pc in next_paths.items():
            if hb not in dist:
                dist[hb] = n; paths[hb] = pc
        geo.append(sum(next_paths.values()))
        sph.append(len(next_arrays))
        maxmult.append(max(next_paths.values()) if next_paths else 0)
        frontier = list(next_arrays.values())
        if len(dist) > max_vertices or not frontier:
            return geo, sph, maxmult, n, len(dist)
    return geo, sph, maxmult, max_radius, len(dist)

def summarize(label, geo, sph, maxmult, reached):
    print(f"\n### {label}  (reached radius {reached}) ###")
    print(f"{'n':>3} {'sphere':>9} {'geo(n)':>11} {'geo/sph':>8} {'maxmult':>8} {'geo_ratio':>9} {'sph_ratio':>9}")
    for n in range(len(geo)):
        gr = geo[n]/geo[n-1] if n>0 and geo[n-1] else float('nan')
        sr = sph[n]/sph[n-1] if n>0 and sph[n-1] else float('nan')
        gs = geo[n]/sph[n] if sph[n] else float('nan')
        print(f"{n:>3} {sph[n]:>9} {geo[n]:>11} {gs:>8.3f} {maxmult[n]:>8} {gr:>9.4f} {sr:>9.4f}")

def main():
    L = 7
    N, dtype, ident, t, z = build_perms(L)
    t2 = t[t]; z2 = z[z]

    # x = t z , y = z t  (Broennimann's K = <x,y>, index 3)
    x = t[z]      # (t z)[i] = t[z[i]]
    y = z[t]
    x2 = inv2 = x[x]; y2 = y[y]

    experiments = {
        "standard S = {t,t^2,z,z^2}": [t, t2, z, z2],
        "S' = {t,t^2,z,z^2,x,x^2} (add x=tz)": [t, t2, z, z2, x, x[x]],
        "S'' = {t,t^2,z,z^2,x,x^2,y,y^2}": [t, t2, z, z2, x, x[x], y, y[y]],
        "K-gens {x,x^2,y,y^2}": [x, x[x], y, y[y]],
    }
    for label, gens in experiments.items():
        geo, sph, maxmult, reached, nv = bfs_full(gens, ident, max_radius=16, max_vertices=1200000)
        summarize(f"{label}  [vertices={nv}]", geo, sph, maxmult, reached)

if __name__ == "__main__":
    main()
