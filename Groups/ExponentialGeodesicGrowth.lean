import Groups.GeodesicGrowth

open Filter

/-!
# From an exponential family of geodesics to exponential geodesic growth

This module isolates the *provable* combinatorial bridge underlying a positive answer to
Brönnimann's Question 1. It plays the same role for Question 1 that `Groups.LinearRecurrenceGrowth`
plays for Question 3: it carries the honest, base-axiom-only content, while the deep
group-specific input is quarantined in `Groups.GuptaFabrykowskiGroup`.

Brönnimann's technique for showing that a group `(G, X)` has *exponential geodesic growth*
(`γ(G, X) > 1`) is to exhibit an exponentially large family of geodesic words whose lengths grow
linearly in a parameter `n`. Concretely, one produces an injection from a set of size `≥ bⁿ`
(with `b > 1`) into the geodesic words of length `k · n`. The number of geodesics of length
`k · n` is then at least `bⁿ`, which is exactly exponential geodesic growth after the linear
rescaling `n ↦ k · n`.

The main theorem here, `hasExponentialGeodesicGrowth_of_family`, is that statement, proved in
full from the definitions. It reduces a positive answer to Question 1 to the purely
group-theoretic task of building such a family for the Gupta–Fabrykowski group with respect to
*some* finite generating set.
-/

namespace PresentedGroup

universe u v

variable {α : Type u} {β : Type v} [Fintype β]

/-- An **exponential family of geodesics** for `(rels, letterValue)`: a base `b > 1`, a linear
length-rescaling factor `k > 0`, and, for all large `n`, an injection from an index set of size
`⌈bⁿ⌉` into the geodesic tuple-words of length `k · n`.

This is the combinatorial hypothesis fed by Brönnimann's Schreier-graph method (and by any
explicit "free sub-language of geodesics" construction): each such injection witnesses at least
`bⁿ` distinct geodesics of length `k · n`. -/
def HasExponentialGeodesicFamily (rels : Set (FreeGroup α))
    (letterValue : β → PresentedGroup rels) : Prop :=
  ∃ (b : ℝ) (k : ℕ), 1 < b ∧ 0 < k ∧
    ∀ᶠ n : ℕ in atTop,
      ∃ emb : Fin ⌈(b : ℝ) ^ n⌉₊ →
          {w : WordTuple β (k * n) // IsGeodesicTupleWordOver rels letterValue w},
        Function.Injective emb

/-- **Bridge lemma (fully proved, base axioms only).** An exponential family of geodesics forces
exponential geodesic growth: the geodesic-counting function satisfies `bⁿ ≤ γ(k · n)` for all
large `n`. -/
theorem hasExponentialGeodesicGrowth_of_family {rels : Set (FreeGroup α)}
    {letterValue : β → PresentedGroup rels}
    (h : HasExponentialGeodesicFamily rels letterValue) :
    HasExponentialGeodesicGrowth rels letterValue := by
  obtain ⟨b, k, hb, hk, H⟩ := h
  refine ⟨b, k, hb, hk, ?_⟩
  filter_upwards [H] with n hn
  obtain ⟨emb, hemb⟩ := hn
  -- The geodesic tuple-words of length `k * n` form a finite type.
  have hfin :
      Finite {w : WordTuple β (k * n) // IsGeodesicTupleWordOver rels letterValue w} :=
    inferInstance
  -- Injectivity gives the cardinality bound `⌈bⁿ⌉ ≤ γ(k · n)`.
  have hcard :
      Nat.card (Fin ⌈(b : ℝ) ^ n⌉₊) ≤
        Nat.card {w : WordTuple β (k * n) // IsGeodesicTupleWordOver rels letterValue w} :=
    Nat.card_le_card_of_injective emb hemb
  have hcardFin : Nat.card (Fin ⌈(b : ℝ) ^ n⌉₊) = ⌈(b : ℝ) ^ n⌉₊ := by
    simp
  -- `γ(k · n)` is by definition the number of geodesic tuple-words of that length.
  have hgeo :
      geodesicGrowth rels letterValue (k * n) =
        Nat.card {w : WordTuple β (k * n) // IsGeodesicTupleWordOver rels letterValue w} :=
    rfl
  have hnat : ⌈(b : ℝ) ^ n⌉₊ ≤ geodesicGrowth rels letterValue (k * n) := by
    rw [hgeo, ← hcardFin]
    exact hcard
  -- Cast to `ℝ` and combine with `bⁿ ≤ ⌈bⁿ⌉`.
  calc
    (b : ℝ) ^ n ≤ (⌈(b : ℝ) ^ n⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (geodesicGrowth rels letterValue (k * n) : ℝ) := by exact_mod_cast hnat

end PresentedGroup
