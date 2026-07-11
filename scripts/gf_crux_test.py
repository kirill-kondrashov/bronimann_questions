#!/usr/bin/env python3
"""Test the candidate crux lemmas for a proof of exponential geodesic growth
of GF w.r.t. S' = {t^,z^,x^}, x=tz.

Builds an exact (dist, #geodesics) oracle by BFS, then:
  (A) tests disjoint-subtree-support ADDITIVITY of the S'-metric:
      if a is supported only in subtree i and b only in subtree j (i!=j),
      is d(ab) == d(a)+d(b)?  (would certify minimality of commuting products)
  (B) finds max-multiplicity elements and inspects their geodesic words.
"""
import numpy as np
from itertools import product as iproduct
from gf_geodesic_explore import build_perms

def build_oracle(L, gens, gen_names, max_radius):
    N, dt, ident, t, z = build_perms(L)
    dist = {ident.tobytes(): 0}
    paths = {ident.tobytes(): 1}
    # store one representative geodesic word (list of gen indices) per element (for inspection)
    frontier = [(ident, ())]
    arrays = {ident.tobytes(): ident}
    for n in range(1, max_radius + 1):
        new = {}
        for g, word in frontier:
            gb = g.tobytes(); gp = paths[gb]
            for gi, s in enumerate(gens):
                h = g[s]; hb = h.tobytes()
                if hb in dist:
                    continue
                if hb in new:
                    new[hb][0] += gp
                else:
                    new[hb] = [gp, h, word + (gi,)]
        if not new:
            break
        nf = []
        for hb, (pc, h, word) in new.items():
            dist[hb] = n; paths[hb] = pc; arrays[hb] = h
            nf.append((h, word))
        frontier = nf
    return N, ident, t, z, dist, paths, arrays

def support_subtrees(perm, N, L):
    """Return set of first-level subtree indices i in {0,1,2} on which perm acts
    nontrivially, OR 'root' if it moves level-1 (not in St(1))."""
    idx = np.arange(N)
    top = idx // (3 ** (L - 1))          # first digit
    img_top = perm.astype(np.int64) // (3 ** (L - 1))
    if not np.array_equal(top, img_top):
        return None  # moves between subtrees (not in St(1))
    moved = perm.astype(np.int64) != idx
    subs = set(np.unique(top[moved]).tolist())
    return subs

def main():
    L = 6
    N, dt, ident, t, z = build_perms(L)
    x = t[z]
    gens = [t, t[t], z, z[z], x, x[x]]
    names = ["t", "T", "z", "Z", "x", "X"]  # T=t^-1 etc.
    R = 11
    N, ident, t, z, dist, paths, arrays = build_oracle(L, gens, names, R)
    print(f"oracle built: {len(dist)} elements, radius {R}, L={L}")

    keymap = {hb: (dist[hb], paths[hb]) for hb in dist}

    # --- Experiment A: disjoint-support additivity ---
    # Collect elements in St(1) supported in a single subtree, grouped by subtree.
    by_sub = {0: [], 1: [], 2: []}
    for hb, p in arrays.items():
        d = dist[hb]
        if d == 0 or d > 5:   # keep short ones so products stay in radius
            continue
        subs = support_subtrees(p, N, L)
        if subs is None or len(subs) != 1:
            continue
        (i,) = tuple(subs)
        by_sub[i].append((hb, p, d))
    print(f"single-subtree elements (d<=5): sub0={len(by_sub[0])} sub1={len(by_sub[1])} sub2={len(by_sub[2])}")

    # test additivity on disjoint pairs (subtree 0 elt) * (subtree 2 elt)
    tested = 0; additive = 0; violations = []
    for (hb_a, pa, da) in by_sub[0][:60]:
        for (hb_b, pb, db) in by_sub[2][:60]:
            prod = pa[pb]  # pa o pb : disjoint supports commute -> = pb o pa
            pkey = prod.tobytes()
            if pkey not in dist:
                continue  # out of computed ball
            dab = dist[pkey]
            tested += 1
            if dab == da + db:
                additive += 1
            else:
                if len(violations) < 8:
                    violations.append((da, db, dab))
    print(f"[A] disjoint (sub0,sub2) products tested={tested}  additive(d(ab)=d(a)+d(b))={additive}")
    if violations:
        print("    sample violations (da,db,d(ab)):", violations)
    # also check commuting: pa o pb == pb o pa
    if by_sub[0] and by_sub[2]:
        pa = by_sub[0][0][1]; pb = by_sub[2][0][1]
        print("    disjoint supports commute?", np.array_equal(pa[pb], pb[pa]))

    # --- Experiment B: max multiplicity elements & their geodesics ---
    # recompute all geodesic words for the top element via DFS over predecessors
    # find max path count at each radius
    print("\n[B] max-multiplicity element per radius and a few geodesic words:")
    for n in range(2, R + 1):
        best = None
        for hb in dist:
            if dist[hb] == n:
                if best is None or paths[hb] > paths[best]:
                    best = hb
        if best is None:
            continue
        # enumerate all geodesic words to 'best' by backward BFS over generators
        words = enumerate_geodesics(best, arrays, dist, gens, names, N, cap=6)
        print(f"  n={n:>2} maxmult={paths[best]:>5}  sample words: {words}")

def enumerate_geodesics(target_hb, arrays, dist, gens, names, N, cap=6):
    # invert generators: inverse index mapping
    inv_idx = {0:1,1:0,2:3,3:2,4:5,5:4}
    target = arrays[target_hb]
    results = []
    def rec(cur_hb, cur_arr, suffix):
        if len(results) >= cap:
            return
        d = dist[cur_hb]
        if d == 0:
            results.append("".join(names[i] for i in reversed(suffix)))
            return
        for gi, s in enumerate(gens):
            # predecessor pred with pred * gen = cur  => pred = cur * gen^{-1}
            pred = cur_arr[gens[inv_idx[gi]]]
            pb = pred.tobytes()
            if pb in dist and dist[pb] == d - 1:
                rec(pb, pred, suffix + (gi,))
                if len(results) >= cap:
                    return
    rec(target_hb, target, ())
    return results

if __name__ == "__main__":
    main()
