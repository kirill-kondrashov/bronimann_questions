#!/usr/bin/env python3
"""Verify the Fibonacci geodesic family  w_k = (t z^{-1})^k  in GF w.r.t.
S' = {t,T,z,Z,x,X}, x=tz  (T=t^-1, Z=z^-1, X=x^-1).

Checks, for k=1..K:
  * d_GF(w_k) == 2k   (minimality survives the branch quotient)
  * #geodesics(w_k)   (is it Fibonacci F(2k+1)?)
and enumerates all geodesic words for small k to expose the length-preserving
tie relation that generates the multiplicity.
"""
import numpy as np
from gf_geodesic_explore import build_perms

def build_oracle_bytes(L, gens, max_radius):
    N, dt, ident, t, z = build_perms(L)
    ib = ident.tobytes()
    dist = {ib: 0}; paths = {ib: 1}
    frontier = [ident]
    for n in range(1, max_radius + 1):
        new = {}
        for g in frontier:
            gp = paths[g.tobytes()]
            for s in gens:
                h = g[s]; hb = h.tobytes()
                if hb in dist:
                    continue
                if hb in new:
                    new[hb][0] += gp
                else:
                    new[hb] = [gp, h]
        if not new:
            break
        nf = []
        for hb, (pc, h) in new.items():
            dist[hb] = n; paths[hb] = pc; nf.append(h)
        frontier = nf
    return N, ident, t, z, dist, paths

INV = {0:1,1:0,2:3,3:2,4:5,5:4}
NAMES = ["t","T","z","Z","x","X"]

def enumerate_all_geodesics(target, gens, dist, cap=None):
    tb = target.tobytes(); d = dist[tb]
    out = []
    def rec(cur, suffix):
        cb = cur.tobytes(); dc = dist[cb]
        if dc == 0:
            out.append("".join(NAMES[i] for i in reversed(suffix)))
            return
        for gi in range(len(gens)):
            pred = cur[gens[INV[gi]]]       # pred = cur * gen^{-1}
            pb = pred.tobytes()
            if pb in dist and dist[pb] == dc - 1:
                rec(pred, suffix + (gi,))
                if cap and len(out) >= cap:
                    return
    rec(target, ())
    return out

def count_geodesics(target, gens, dist):
    # dynamic count over the geodesic DAG (memoized by distance layers)
    from functools import lru_cache
    memo = {}
    def cnt(cb_bytes, cur):
        if cb_bytes in memo: return memo[cb_bytes]
        dc = dist[cb_bytes]
        if dc == 0:
            memo[cb_bytes] = 1; return 1
        tot = 0
        for gi in range(len(gens)):
            pred = cur[gens[INV[gi]]]; pb = pred.tobytes()
            if pb in dist and dist[pb] == dc - 1:
                tot += cnt(pb, pred)
        memo[cb_bytes] = tot; return tot
    return cnt(target.tobytes(), target)

def fib(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a

def main():
    L = 6
    N, dt, ident, t, z = build_perms(L)
    x = t[z]
    gens = [t, t[t], z, z[z], x, x[x]]
    R = 12
    N, ident, t, z, dist, paths = build_oracle_bytes(L, gens, R)
    print(f"oracle: {len(dist)} elements to radius {R}, L={L}\n")

    Z = z[z]            # z^{-1}
    # w_k = (t z^{-1})^k
    print(f"{'k':>2} {'len=2k':>6} {'d_GF(w_k)':>9} {'#geodesics':>11} {'F(2k+1)':>9} {'match':>6}")
    w = ident.copy()
    tZ = t[Z]           # element t*z^{-1} (apply z^{-1} then t): (t o Z)
    for k in range(1, R//2 + 1):
        w = w[tZ] if k>1 else tZ.copy()   # w = (tZ)^k  as repeated composition
        wb = w.tobytes()
        if wb not in dist:
            print(f"{k:>2} {2*k:>6}   >R (not in ball)")
            continue
        d = dist[wb]; ng = paths[wb]; f = fib(2*k+1)
        print(f"{k:>2} {2*k:>6} {d:>9} {ng:>11} {f:>9} {str(d==2*k and ng==f):>6}")

    # enumerate all geodesics for small k to see the tie relation
    print("\nAll geodesic words of w_k for small k:")
    w = tZ.copy()
    for k in range(1, 4):
        cur = w if k==1 else cur
        target = tZ.copy()
        tmp = tZ.copy()
        for _ in range(k-1):
            tmp = tmp[tZ]
        words = enumerate_all_geodesics(tmp, gens, dist)
        print(f"  k={k} (element (tZ)^{k}, len {2*k}): {len(words)} geodesics:")
        for wd in sorted(words):
            print(f"       {wd}")

if __name__ == "__main__":
    main()
