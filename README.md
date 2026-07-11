# Brönnimann Question 3 — a Lean formalization

A self-contained Lean 4 / mathlib formalization of the positive answer to **Question 3** of
Brönnimann's *Geodesic growth of groups* (2016):

> Is there a group with solvable word problem and irrational geodesic growth?

The answer is **yes**. The witness is Bodart's virtually Engel group (Bodart, *Intermediate
geodesic growth in virtually nilpotent groups*, 2025), which is virtually nilpotent — hence has
solvable word problem — and has intermediate geodesic growth, so its geodesic growth series is
irrational.

A standalone mathematical note on the question and its resolution (independent of the Lean
development) is available as
[PDF](docs/bronnimann_question_3/proof.pdf) / [source](docs/bronnimann_question_3/proof.tex).

> **Also in this repository: Brönnimann Question 1 (work in progress).** A parallel layout targets
> a positive answer to Question 1 — *does the Gupta–Fabrykowski group have exponential geodesic
> growth for some generating set?* — which is **open**. See
> [Brönnimann Question 1 (in progress)](#brönnimann-question-1-in-progress) below.

## At a glance

- Main entrypoint: [`Groups/BronnimannQuestion3.lean`](./Groups/BronnimannQuestion3.lean)
  - `BronnimannQuestion3.positive_answer_of_witness` — fully local witness-packaging theorem:
    any explicit witness with solvable word problem and irrational geodesic growth yields a
    base-axiom-clean proof of the existential statement.
  - `BronnimannQuestion3.positive_answer` — the unconditional-shape Question 3 theorem,
    instantiated with Bodart's virtually Engel group.
- Supporting modules:
  - `Groups.GeodesicGrowth` — generic definitions of solvable word problem,
    rational / irrational geodesic growth, and exponential geodesic growth;
  - `Groups.LinearRecurrenceGrowth` — coarse growth equivalence and the
    linear-recurrence / polynomial-bound analysis;
  - `Groups.VirtuallyEngelGroup` — Bodart's virtually Engel presentation, its computable
    coordinate model, and the growth estimate;
  - `Groups.EngelGeodesicGrowth`, `Groups.StollPansu` — geodesic-growth groundwork and the
    Stoll/Pansu-type nilpotent-geometry inputs.
- Question 1 modules (in progress):
  - `Groups.ExponentialGeodesicGrowth` — the provable bridge (an exponential family of geodesics
    forces exponential geodesic growth);
  - `Groups.GuptaFabrykowskiGroup` — the Gupta–Fabrykowski witness and the single deep axiom;
  - `Groups.BronnimannQuestion1` — the Question 1 target statement and packaging theorem.

## Toolchain and dependencies

| Component | Version |
| --- | --- |
| Lean | `leanprover/lean4:v4.27.0` |
| mathlib | `v4.27.0` |
| doc-gen4 | `v4.27.0` |

## Common commands

| Task | Command |
| --- | --- |
| Fetch mathlib cache | `make cache` |
| Build everything | `make build` |
| Check axioms | `make check` |
| Verify README checker output | `make verify` |
| Refresh cache + build + check | `make auto-build` |
| Build docs | `make docs` |
| Build the standalone report | `make question3-report` |
| Direct `lake` build | `lake build` |
| Direct checker run | `lake env bash ./scripts/check_axioms.sh` |

First-time setup fetches the prebuilt mathlib cache to avoid a full mathlib rebuild:

```bash
make cache
make build
```

## Verification policy

The checker (`scripts/check_axioms.sh` driving the `check_axioms` executable) confirms that the
two Question 3 theorems:

- do not use `sorry`;
- depend only on the base axioms `propext`, `Quot.sound`, `Classical.choice`, plus explicitly
  reported temporary axiom debt;
- build the top-level `Groups` library, including `Groups.BronnimannQuestion3`.

`BronnimannQuestion3.positive_answer_of_witness` is conditional — the witness properties are
hypotheses — so the checker sees no extra axioms beyond the core ones.

`BronnimannQuestion3.positive_answer` instantiates the packaging theorem with Bodart's virtually
Engel group. Its axiom dependencies include the two remaining internal-facing axioms
`VirtuallyEngel.theorem_4_upper` and `VirtuallyEngel.theorem_4_lower` — the one-sided halves of
Bodart's growth-equivalence `γ(n) ≍ exp(n^(3/5) log n)`, isolating the deep Stoll [Sto98] /
Pansu [Pan83] nilpotent-geometry inputs — together with the compiler-side axioms
`Lean.ofReduceBool` and `Lean.trustCompiler` introduced by the `native_decide` step in the word
problem decision procedure. All of these are treated as temporary allowed axiom debt and are
reported explicitly by the checker.

The former internal-facing axioms `VirtuallyEngel.toCoordGroup_injective` and
`VirtuallyEngel.irrationalGeodesicGrowth` have been discharged as theorems, and the former single
axiom `VirtuallyEngel.theorem_4` is now a *proved theorem*.

## Formalization structure

The Lean development mirrors the mathematical note but adds the machine-checked internals. The
witness is Bodart's virtually Engel group

```
G = ⟨ a, t | t² = 1,  C = [aᵗ,[a,aᵗ]],  [C,a] = 1,  [C,aᵗ] = 1 ⟩,
    aᵗ = t⁻¹at,  C = [a,[a,aᵗ]],   alphabet  S = {a, a⁻¹, t}.
```

**Computable coordinate model.** The nilpotent part is modelled by integer coordinates
`(u, v, A, B) ∈ ℤ⁴` (two diagonal directions `u,v`, an area term `A`, and three times a
barycentric term `B`) with multiplication

```
(u,v,A,B)(u',v',A',B') =
  (u+u', v+v', A+A'+vu'−uv', B+B'+3(u−v)A'+(2(u−v)+(u'−v'))(vu'−uv')),
```

and the order-two reflection `σ(u,v,A,B) = (−v,−u,−A,−B)`. The group model is the semidirect
product `CoordGroup = EngelCoords ⋊ Symmetry`; `a ↦ (1,0,0,0)`, `t ↦` the symmetry. The four
relators of the presentation are verified in this model, giving a canonical homomorphism
`toCoordGroup`. The lattice generated by the diagonal steps is cut out internally by the two
congruences `A + uv ≡ 0 (mod 2)` and `B − 3A(u−v) − u²v + 2uv² ≡ 0 (mod 6)`, proved stable under
multiplication, inversion, and reflection. Normal forms use the Hall-convention commutator
`a⁻¹(aᵗ)⁻¹a aᵗ` (not mathlib's literal `[a,aᵗ]`), so that each lattice point is reconstructed
exactly from an explicit Hall normal-form word.

**Axiom status of `positive_answer`** (`A1`/`A2`/`A3` refer to the three original witness facts):

- **A1 — injectivity of `toCoordGroup`** (`toCoordGroup_injective`): **discharged as a theorem.**
  Injectivity is reduced to a set-theoretic retract (Hall normal-form reconstruction) being a
  left inverse of `toCoordGroup`, proved by a free-group word induction using the Hall
  commutation identities and the `T`-conjugation identity. Solvable word problem follows, since
  `CoordGroup` has decidable equality.
- **A3 — asymptotic-to-irrationality bridge** (`irrationalGeodesicGrowth`): **discharged as a
  theorem** in `Groups.LinearRecurrenceGrowth`. A sub-exponential integer sequence satisfying a
  constant-coefficient linear recurrence is polynomially bounded (companion-operator /
  generalized-eigenspace analysis; eigenvalues of modulus `≤ 1`), so an intermediate-growth
  sequence is irrational.
- **A2 — Bodart's growth estimate** (`theorem_4`): **proved theorem**, stated as the growth
  equivalence `γ(n) ≍ exp(n^(3/5) log n)` via
  `LinearRecurrenceGrowth.CoarseGrowth.CoarseEquiv`. It is assembled from two named sub-axioms
  isolating the deep metric-geometric inputs:
  - `theorem_4_upper`: `γ(n) ≤ c₂·exp(n^(3/5) log n)` eventually (Stoll [Sto98] / Pansu [Pan83]
    via Bodart §2–§3);
  - `theorem_4_lower`: `c₁·exp(κ·n^(3/5) log n) ≤ γ(n)` eventually, some `κ ∈ (0,1]` (Bodart §4
    explicit geodesic family).

  The lower half only controls the exponent up to the smaller constant `κ < 1`; a *strict*
  two-sided bound against a single `exp(n^(3/5) log n)` would be **false** (the ratio
  `exp(κ·n^(3/5)logn)/exp(n^(3/5)logn) → 0`). The argument-rescaling freedom of `≍` reconciles
  the two constants (pick `k` with `κ·k^(3/5) ≥ 1`), so `theorem_4` follows. `theorem_4_upper`
  and `theorem_4_lower` are the sole remaining internal-facing axioms; discharging them (from
  scratch, via `Groups.StollPansu` and the polynomial reachability box in
  `Groups.EngelGeodesicGrowth`) is the remaining internal work.

## Reproducing the check

```bash
make check
make verify
```

<details>
<summary>Expected <code>make check</code> / <code>make verify</code> output</summary>

Expected Output:

```text
✅ The proof of 'BronnimannQuestion3.positive_answer_of_witness' is free of 'sorry' and uses only base axioms.
Axioms used:
- propext
- Quot.sound
- Classical.choice
🟡 The proof of 'BronnimannQuestion3.positive_answer' is free of 'sorry' but relies on temporary allowed axiom debt.
Axioms used:
- propext
- Quot.sound
- Classical.choice
- Lean.ofReduceBool
- Lean.trustCompiler
- VirtuallyEngel.theorem_4_upper
- VirtuallyEngel.theorem_4_lower
Temporarily allowed non-base axioms (must be proved later):
- Lean.ofReduceBool
- Lean.trustCompiler
- VirtuallyEngel.theorem_4_upper
- VirtuallyEngel.theorem_4_lower
✅ The proof of 'BronnimannQuestion1.positive_answer_of_witness' is free of 'sorry' and uses only base axioms.
Axioms used:
- propext
- Quot.sound
- Classical.choice
🟡 The proof of 'BronnimannQuestion1.positive_answer' is free of 'sorry' but relies on temporary allowed axiom debt.
Axioms used:
- propext
- Quot.sound
- Classical.choice
- GuptaFabrykowski.standardGeodesicFamily
Temporarily allowed non-base axioms (must be proved later):
- GuptaFabrykowski.standardGeodesicFamily
🟡 The proof of 'GuptaFabrykowski.positive_answer'' is free of 'sorry' but relies on temporary allowed axiom debt.
Axioms used:
- propext
- Quot.sound
- Classical.choice
- GuptaFabrykowski.fibFamilyMinimal
Temporarily allowed non-base axioms (must be proved later):
- GuptaFabrykowski.fibFamilyMinimal
✅ All checked items are free of 'sorry'. Temporary axiom debt (Theorem 4 upper/lower bounds) is explicitly allowed.
```

</details>

## Brönnimann Question 1 (in progress)

> **Question 1 (Brönnimann, 2016).** Does the Gupta–Fabrykowski group have exponential geodesic
> growth for some generating set?

Unlike Question 3, **Question 1 is open**. Brönnimann established exponential geodesic growth for
the Grigorchuk groups, the Gupta–Sidki `p`-groups and other branch groups via a Schreier-graph
argument, but that method provably fails for the Gupta–Fabrykowski group `GF`; Bodart (2025)
singles `GF` out as "the simplest open example". This part of the repository lays out the
formalization *targeting a positive answer* (exponential geodesic growth), mirroring the
Question 3 development: the deep, open input is quarantined as a single named axiom, and
everything else is a genuine theorem.

A standalone note is available as
[source](docs/bronnimann_question_1/proof.tex) (build with `make question1-report`).

**Target statement.** [`Groups/BronnimannQuestion1.lean`](./Groups/BronnimannQuestion1.lean)

```
BronnimannQuestion1.PositiveAnswer :=
  ∃ (β : Type) (_ : Fintype β) (letterValue : β → GuptaFabrykowski.Group),
    HasExponentialGeodesicGrowth GuptaFabrykowski.relators letterValue
```

The group is fixed (it is `GF`); the existential ranges over the finite generating set, matching
"for some generating set".

- `BronnimannQuestion1.positive_answer_of_witness` — fully local packaging theorem: any finite
  generating set of `GF` with exponential geodesic growth yields a positive answer. Depends only
  on the core axioms.
- `BronnimannQuestion1.positive_answer` — the target theorem, instantiated with the standard
  generating set `S = {a, a², b, b²}`. Its only non-core dependency is the single deep axiom
  `GuptaFabrykowski.standardGeodesicFamily`.

**The provable bridge.** [`Groups/ExponentialGeodesicGrowth.lean`](./Groups/ExponentialGeodesicGrowth.lean)
proves, from the definitions and using only the base axioms, that an *exponential family of
geodesics* forces exponential geodesic growth
(`PresentedGroup.hasExponentialGeodesicGrowth_of_family`): if for all large `n` there is an
injection from a `⌈bⁿ⌉`-element index set (`b > 1`) into the geodesics of length `k · n`, then the
geodesic-counting function satisfies `bⁿ ≤ γ(k · n)`. This is the Question 1 analogue of the
linear-recurrence analysis carried by `Groups.LinearRecurrenceGrowth` for Question 3.

**The witness and the deep axiom.** [`Groups/GuptaFabrykowskiGroup.lean`](./Groups/GuptaFabrykowskiGroup.lean)
sets up `GF = ⟨a, b⟩` (rooted `3`-cycle `a`, directed `b = (a, 1, b)`) with the standard alphabet
`S = {a, a², b, b²}`, and records the deep open input as

```
axiom GuptaFabrykowski.standardGeodesicFamily :
    PresentedGroup.HasExponentialGeodesicFamily relators letterValue
```

This is the single precisely-scoped statement carrying the mathematical difficulty of Question 1,
directly analogous to Bodart's `theorem_4_upper/lower`. `GuptaFabrykowski.hasExponentialGeodesicGrowth`
then follows as a theorem via the bridge above.

**A sharper reduction: the enriched-generator Fibonacci family.**
[`Groups/GuptaFabrykowskiFibonacci.lean`](./Groups/GuptaFabrykowskiFibonacci.lean) replaces the
*existence* axiom above by an **explicit** family, shrinking the open content to one concrete
word-length inequality. Work with the enriched symmetric generating set
`S' = {t, t⁻¹, z, z⁻¹, x, x⁻¹}`, where `t = a`, `z = b`, `x = a b = t z`, and consider the words
`wₙ = (t z⁻¹)ⁿ`. Because `b³ = 1` (a *provable* relator here, since `GF`'s order-`3` generators
are recorded explicitly), `z⁻¹ = z²`, so `t z⁻¹ = t z² = (t z) z = x z`: each length-`2` block
`[t, z⁻¹]` represents the same element as `[x, z]`. Choosing per block between the two spellings
gives `2ⁿ` distinct words of length `2 n`, all equal to `wₙ`.

- **Proved unconditionally** (`GuptaFabrykowski.geodesicGrowth_ge`): from the group axioms and
  `b³ = 1`, there is an injection `(Fin n → Bool) ↪ {length-2n words evaluating to (t z⁻¹)ⁿ}`, so
  once these words are geodesic, `2ⁿ ≤ γ(2 n)`.
- **The single deep axiom** `GuptaFabrykowski.fibFamilyMinimal`: `d_{S'}((t z⁻¹)ⁿ) ≥ 2 n`, i.e.
  no word over `S'` shorter than `2 n` represents `wₙ`. This lone inequality is the entire
  remaining open kernel of Question 1 (the branch relators never shorten `(t z⁻¹)ⁿ`; `GF` is
  amenable, so the usual quasimorphism lower bounds do not apply).
- `GuptaFabrykowski.positive_answer'` assembles these into a second positive answer to
  Question 1, this time via `S'`, depending only on `fibFamilyMinimal`.

**Remaining formalization work (axiom debt to discharge).**

1. **Pin down `GF`.** `GuptaFabrykowski.relators` is currently `{a³, b³} ∪ deepRelators`, where
   `GuptaFabrykowski.deepRelators` is an `opaque` placeholder for the (recursively defined,
   infinite) branch relators — the kernel of the self-similar representation
   `FreeGroup {a, b} → Aut(T₃)` with the order-`3` relators factored out. Replace it by the
   explicit self-similar/branch construction. No statement below depends on its internal form.
2. **Discharge `standardGeodesicFamily`** (standard generating set) **and/or `fibFamilyMinimal`**
   (enriched set `S'`). The latter is now a single sharp inequality `d_{S'}((t z⁻¹)ⁿ) ≥ 2 n`;
   proving it resolves Question 1 affirmatively, since the exponential count is already a theorem.

## References

Selected references for the mathematics are collected under [`refs/`](./refs/), including
Brönnimann (2016), Bodart (2025), Stoll (1998), Pansu (1983), Breuillard (2014), and
Bishop–Elder (2022).

## CI workflow (GitHub Actions)

- `.github/workflows/lean_action_ci.yml`
- Pull requests, pushes, and manual runs all execute a single `leanprover/lean-action` build job.
- Workflow concurrency is enabled with `cancel-in-progress: true`.

## Author

Kirill Kondrashov.
