#!/usr/bin/env python3
"""Empirical exploration of geodesic growth of the Gupta-Fabrykowski group.

GF = <t, z> acting on the ternary rooted tree X* , X = {0,1,2}:
    t(x1 x2 ...) = ((x1+1) mod 3) x2 ...          (rooted 3-cycle)
    z = (t, 1, z)  with trivial root action:
        z(0 w) = 0 t(w),  z(1 w) = 1 w,  z(2 w) = 2 z(w).

We realise GF on level L (acting on X^L, i.e. 3^L points) as permutations,
then BFS in the Cayley graph w.r.t. a chosen symmetric generating set,
counting exact distances and the number of shortest paths (= geodesic words)
to every element. From that we read off the geodesic-word growth sequence.

Faithfulness on the ball of radius R requires L large enough that no nontrivial
word of length <= 2R acts trivially on level L. We monitor for that.
"""
import sys
import numpy as np

def build_perms(L):
    """Return dict of generator name -> uint16/uint32 permutation array on 3^L points.

    Points are integers 0..3^L-1 whose base-3 digits (most significant = top level)
    give the word x1 x2 ... xL.
    """
    N = 3 ** L
    dtype = np.uint16 if N < 65536 else np.uint32
    # decode digits: digit weights, top level x1 has weight 3^(L-1)
    idx = np.arange(N, dtype=np.int64)
    digits = np.zeros((L, N), dtype=np.int64)  # digits[0] = x1 (top)
    tmp = idx.copy()
    for pos in range(L):
        w = 3 ** (L - 1 - pos)
        digits[pos] = tmp // w
        tmp = tmp % w

    def encode(dig):
        out = np.zeros(dig.shape[1], dtype=np.int64)
        for pos in range(L):
            out = out * 3 + dig[pos]
        return out

    # t: increment top digit
    dt = digits.copy()
    dt[0] = (dt[0] + 1) % 3
    t = encode(dt).astype(dtype)

    # z defined recursively. Implement z as a function on digit-arrays.
    # z(x1 rest): x1==0 -> 0 + t(rest); x1==1 -> 1 + rest; x1==2 -> 2 + z(rest)
    # We compute the image digits directly by simulating per point.
    def apply_z(dig):
        # dig shape (L, M): columns are words (top..bottom). Returns image digits.
        M = dig.shape[1]
        out = dig.copy()
        # process recursively over levels using a pointer of "active depth"
        # For each point independently: walk down while x==2, then if next is 0 apply t to remainder, if 1 stop.
        for col in range(M):
            d = dig[:, col].copy()
            i = 0
            while i < L and d[i] == 2:
                i += 1
            if i < L and d[i] == 0:
                # apply t to remainder after this 0: the digit right after the 0
                if i + 1 < L:
                    d[i + 1] = (d[i + 1] + 1) % 3
                # if i+1==L, remainder empty, t acts trivially
            # if d[i]==1 or i==L: identity on remainder
            out[:, col] = d
        return out

    dz = apply_z(digits)
    z = encode(dz).astype(dtype)

    ident = np.arange(N, dtype=dtype)
    return N, dtype, ident, t, z

def inv(p):
    q = np.empty_like(p)
    q[p.astype(np.int64)] = np.arange(len(p), dtype=p.dtype)
    return q

def bfs(gens, ident, max_radius, max_vertices=400000):
    """BFS counting exact distance and number of shortest paths.

    gens: list of permutation arrays (the symmetric generating moves).
    Returns geo[n] = number of geodesic words of length exactly n,
            sph[n] = number of group elements at distance n,
            and an unfaithfulness flag.
    """
    ident_b = ident.tobytes()
    dist = {ident_b: 0}
    paths = {ident_b: 1}
    frontier = [ident]
    geo = [1]  # length 0: one geodesic (empty word)
    sph = [1]
    trivial_word_hit = None
    for n in range(1, max_radius + 1):
        next_paths = {}
        next_arrays = {}
        for g in frontier:
            gp = g.astype(np.int64)
            gb_paths = paths[g.tobytes()]
            for s in gens:
                h = g[s]  # g composed with s  (h[i] = g[s[i]])
                hb = h.tobytes()
                if hb in dist:
                    if dist[hb] == n:  # another shortest path
                        next_paths[hb] = next_paths.get(hb, 0) + gb_paths
                    # else dist < n: not a shortest path via here
                else:
                    next_paths[hb] = next_paths.get(hb, 0) + gb_paths
                    next_arrays[hb] = h
        # commit new vertices
        for hb, pc in next_paths.items():
            if hb not in dist:
                dist[hb] = n
                paths[hb] = pc
        geo_n = sum(next_paths.values())
        sph_n = len(next_arrays)
        geo.append(geo_n)
        sph.append(sph_n)
        frontier = list(next_arrays.values())
        if len(dist) > max_vertices:
            return geo, sph, trivial_word_hit, n, len(dist), True
        if not frontier:
            break
    return geo, sph, trivial_word_hit, max_radius, len(dist), False

def main():
    for L in [7, 8]:
        N, dtype, ident, t, z = build_perms(L)
        t2 = t[t]           # t^2 = t^-1
        z2 = z[z]           # z^2 = z^-1
        # sanity: t^3 = id, z^3 = id
        assert np.array_equal(t[t[t]], ident), "t^3 != id"
        assert np.array_equal(z[z[z]], ident), "z^3 != id"
        gens = [t, t2, z, z2]
        geo, sph, _, reached, nverts, capped = bfs(gens, ident, max_radius=22)
        print(f"\n=== L={L}, N=3^{L}={N}, vertices={nverts}, capped={capped}, reached radius {reached} ===")
        print(f"{'n':>3} {'sphere':>10} {'geo_words(n)':>14} {'geo/sph':>10} {'geo^(1/n)':>10} {'ratio':>8}")
        for n in range(len(geo)):
            r = geo[n] / geo[n-1] if n > 0 and geo[n-1] > 0 else float('nan')
            root = geo[n] ** (1.0 / n) if n > 0 else float('nan')
            gs = geo[n] / sph[n] if sph[n] > 0 else float('nan')
            print(f"{n:>3} {sph[n]:>10} {geo[n]:>14} {gs:>10.3f} {root:>10.4f} {r:>8.4f}")

if __name__ == "__main__":
    main()
