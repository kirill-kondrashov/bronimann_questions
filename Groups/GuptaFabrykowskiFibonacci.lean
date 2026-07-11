import Groups.GuptaFabrykowskiGroup
import Groups.BronnimannQuestion1

open Filter

namespace GuptaFabrykowski

open PresentedGroup

/-!
# The enriched-generator Fibonacci family for Question 1

This module sharpens the Question 1 development of `Groups.GuptaFabrykowskiGroup`. Instead of
axiomatising the entire *existence* of an exponential family of geodesics, it exhibits one
**explicit** family and proves — from the group axioms and the single provable relator `b³ = 1` —
that it already contains exponentially many geodesic words, reducing the open content of
Question 1 to a single, razor-sharp word-length inequality.

## The family

Work with the enriched symmetric generating set

  `S' = {t, t⁻¹, z, z⁻¹, x, x⁻¹}`,  where `t = a`, `z = b`, `x = a b = t z`.

Consider the words `wₖ = (t z⁻¹)ᵏ`, of length `2k` in `S'`. Because `b` has order `3`, we have
`z⁻¹ = z²`, hence

  `t z⁻¹ = t z² = (t z) z = x z`.

So each length-`2` block `[t, z⁻¹]` represents the *same group element* `g₀ = t z⁻¹` as the block
`[x, z]`. Choosing independently, per block, between the spelling `[t, z⁻¹]` and the spelling
`[x, z]` produces `2ᵏ` **distinct words** of length `2k`, all representing `wₖ = g₀ᵏ`. Since
`t ≠ x` as letters of `S'`, these words are pairwise distinct.

## What is proved vs. assumed

* **Proved (from group axioms + `b³ = 1`)**: all `2ᵏ` block spellings evaluate to `g₀ᵏ` and are
  pairwise distinct — an honest injection `(Fin k → Bool) ↪ {length-2k words evaluating to g₀ᵏ}`.
* **The one remaining deep axiom** `fibFamilyMinimal`: `wₖ` genuinely has word length `2k`, i.e.
  no shorter word over `S'` represents it (`d_{S'}(g₀ᵏ) ≥ 2k`). This single inequality is the
  entire open kernel of Question 1; combined with the elementary count it makes every one of the
  `2ᵏ` words *geodesic*, giving `2ᵏ ≤ γ(2k)` and hence exponential geodesic growth.
-/

/-- Enriched symmetric alphabet `S' = {t, t⁻¹, z, z⁻¹, x, x⁻¹}` with `t = a`, `z = b`, `x = a b`. -/
inductive Letter' where
  | t
  | ti
  | z
  | zi
  | x
  | xi
  deriving DecidableEq, Fintype

/-- Interpretation of the enriched alphabet in `GF`. -/
def letterValue' : Letter' → Group
  | .t => mk relators A
  | .ti => mk relators A⁻¹
  | .z => mk relators B
  | .zi => mk relators B⁻¹
  | .x => mk relators (A * B)
  | .xi => mk relators (A * B)⁻¹

/-- The core element `g₀ = t z⁻¹` whose powers form the Fibonacci family. -/
def g0 : Group :=
  letterValue' Letter'.t * letterValue' Letter'.zi

/-! ### Evaluation of words as products -/

private theorem evalWordOver_foldl {α β} (rels : Set (FreeGroup α))
    (lv : β → PresentedGroup rels) (w : List β) (init : PresentedGroup rels) :
    w.foldl (fun g a => g * lv a) init = init * (w.map lv).prod := by
  induction w generalizing init with
  | nil => simp
  | cons a w ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem evalWordOver_eq_prod {α β} (rels : Set (FreeGroup α))
    (lv : β → PresentedGroup rels) (w : List β) :
    evalWordOver rels lv w = (w.map lv).prod := by
  unfold evalWordOver
  rw [evalWordOver_foldl, one_mul]

theorem evalWordOver_append {α β} (rels : Set (FreeGroup α))
    (lv : β → PresentedGroup rels) (u v : List β) :
    evalWordOver rels lv (u ++ v) =
      evalWordOver rels lv u * evalWordOver rels lv v := by
  simp [evalWordOver_eq_prod, List.map_append, List.prod_append]

/-! ### The two spellings of a block -/

/-- The two length-`2` spellings of the block `g₀ = t z⁻¹`: `false ↦ [t, z⁻¹]` and
`true ↦ [x, z]`. -/
def blk : Bool → List Letter'
  | false => [Letter'.t, Letter'.zi]
  | true => [Letter'.x, Letter'.z]

/-- Both block spellings evaluate to the same group element `g₀`. The `true` case uses `b³ = 1`
(so `z² = z⁻¹`) to identify `x z = t z⁻¹`. -/
theorem blk_eval : ∀ s, evalWordOver relators letterValue' (blk s) = g0 := by
  intro s
  cases s with
  | false =>
      simp only [blk, evalWordOver_eq_prod, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, g0]
  | true =>
      have hb : (mk relators B) ^ 3 = 1 := by rw [← map_pow]; exact b_cubed
      have h3 : mk relators B * (mk relators B * mk relators B) = 1 := by
        rw [← pow_three]; exact hb
      have hsq : mk relators B * mk relators B = (mk relators B)⁻¹ :=
        (inv_eq_of_mul_eq_one_right h3).symm
      simp only [blk, evalWordOver_eq_prod, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, letterValue', g0, map_mul, map_inv]
      rw [mul_assoc, hsq]

/-! ### Block words and their evaluation, length and decoding -/

/-- The word obtained by concatenating, for each Boolean choice, the corresponding block
spelling. -/
def word (l : List Bool) : List Letter' :=
  (l.map blk).flatten

private theorem word_cons (b : Bool) (l : List Bool) :
    word (b :: l) = blk b ++ word l := by
  simp [word, List.flatten_cons]

/-- Every block word `word l` represents `g₀ ^ l.length`. -/
theorem word_eval (l : List Bool) :
    evalWordOver relators letterValue' (word l) = g0 ^ l.length := by
  induction l with
  | nil => simp [word, evalWordOver_eq_prod]
  | cons b l ih =>
      rw [word_cons, evalWordOver_append, blk_eval, ih, List.length_cons, pow_succ']

/-- Every block word `word l` has length `2 * l.length`. -/
theorem word_length (l : List Bool) : (word l).length = 2 * l.length := by
  induction l with
  | nil => simp [word]
  | cons b l ih =>
      have hb2 : (blk b).length = 2 := by cases b <;> rfl
      rw [word_cons, List.length_append, ih, List.length_cons, hb2]; ring

/-- Decoder recovering the Boolean choice string from a block word: it reads two letters at a
time, using the first letter (`t` vs. `x`) to recover each bit. -/
def decode : List Letter' → List Bool
  | Letter'.t :: _ :: rest => false :: decode rest
  | Letter'.x :: _ :: rest => true :: decode rest
  | _ => []

private theorem decode_t (a : Letter') (rest : List Letter') :
    decode (Letter'.t :: a :: rest) = false :: decode rest := rfl

private theorem decode_x (a : Letter') (rest : List Letter') :
    decode (Letter'.x :: a :: rest) = true :: decode rest := rfl

/-- The decoder is a left inverse of `word`, so distinct choice strings give distinct words. -/
theorem decode_word (l : List Bool) : decode (word l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b with
      | false =>
          have hw : word (false :: l) = Letter'.t :: Letter'.zi :: word l := by
            rw [word_cons]; rfl
          rw [hw, decode_t, ih]
      | true =>
          have hw : word (true :: l) = Letter'.x :: Letter'.z :: word l := by
            rw [word_cons]; rfl
          rw [hw, decode_x, ih]

theorem word_injective : Function.Injective word := by
  intro l₁ l₂ h
  have := congrArg decode h
  rwa [decode_word, decode_word] at this

/-! ### The Fibonacci geodesic family and the deep axiom -/

/-- **Deep open input — Question 1 (sharp form).**

The word `wₙ = (t z⁻¹)ⁿ = g₀ⁿ` genuinely has word length `2 n` with respect to the enriched
generating set `S'`: no word over `S'` shorter than `2 n` represents it. Equivalently
`d_{S'}(g₀ⁿ) ≥ 2 n`.

This single inequality is the entire remaining mathematical content of Question 1. Its proof
requires showing that the branch relators of `GF` never shorten `(t z⁻¹)ⁿ`; since `GF` is
amenable (no nontrivial quasimorphisms) the standard geometric lower-bound tools do not apply,
which is precisely why Question 1 is open. Everything else in this module — including the
`2ⁿ` distinct spellings — is proved unconditionally from the group axioms and `b³ = 1`. -/
axiom fibFamilyMinimal (n : ℕ) (v : List Letter') :
    evalWordOver relators letterValue' v = g0 ^ n → 2 * n ≤ v.length

theorem word_ofFn_length {n : ℕ} (s : Fin n → Bool) :
    (word (List.ofFn s)).length = 2 * n := by
  rw [word_length, List.length_ofFn]

/-- The geodesic tuple word of length `2 n` associated with a Boolean choice string `s`. -/
def famTuple {n : ℕ} (s : Fin n → Bool) : WordTuple Letter' (2 * n) :=
  fun i => (word (List.ofFn s)).get (Fin.cast (word_ofFn_length s).symm i)

theorem ofFn_famTuple {n : ℕ} (s : Fin n → Bool) :
    List.ofFn (famTuple s) = word (List.ofFn s) := by
  have h := List.ofFn_congr (word_ofFn_length s) (List.get (word (List.ofFn s)))
  rw [List.ofFn_get] at h
  exact h.symm

/-- Each family word is geodesic: its minimal-length property is exactly `fibFamilyMinimal`. -/
theorem famTuple_isGeodesic {n : ℕ} (s : Fin n → Bool) :
    IsGeodesicTupleWordOver relators letterValue' (famTuple s) := by
  rw [IsGeodesicTupleWordOver, ofFn_famTuple]
  intro v hv
  rw [word_eval, List.length_ofFn] at hv
  rw [word_ofFn_length]
  exact fibFamilyMinimal n v hv

/-- Injection from Boolean strings of length `n` into geodesic tuple words of length `2 n`. -/
def famEmbedding (n : ℕ) :
    (Fin n → Bool) →
      {w : WordTuple Letter' (2 * n) // IsGeodesicTupleWordOver relators letterValue' w} :=
  fun s => ⟨famTuple s, famTuple_isGeodesic s⟩

theorem famEmbedding_injective (n : ℕ) : Function.Injective (famEmbedding n) := by
  intro s₁ s₂ h
  have hf : famTuple s₁ = famTuple s₂ := congrArg Subtype.val h
  have h2 : word (List.ofFn s₁) = word (List.ofFn s₂) := by
    rw [← ofFn_famTuple, ← ofFn_famTuple, hf]
  exact List.ofFn_inj.mp (word_injective h2)

/-- **Elementary exponential lower bound (theorem).** There are at least `2ⁿ` geodesic words of
length `2 n`, coming from the `2ⁿ` distinct block spellings of `g₀ⁿ`. -/
theorem geodesicGrowth_ge (n : ℕ) :
    2 ^ n ≤ PresentedGroup.geodesicGrowth relators letterValue' (2 * n) := by
  have hcard : Nat.card (Fin n → Bool) ≤
      Nat.card {w : WordTuple Letter' (2 * n) //
        IsGeodesicTupleWordOver relators letterValue' w} :=
    Nat.card_le_card_of_injective _ (famEmbedding_injective n)
  have hbool : Nat.card (Fin n → Bool) = 2 ^ n := by
    simp [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
  rw [hbool] at hcard
  exact hcard

/-- **Question 1 witness via the sharp family (theorem, modulo `fibFamilyMinimal`).**

The Gupta–Fabrykowski group has exponential geodesic growth for the enriched generating set
`S' = {t, t⁻¹, z, z⁻¹, x, x⁻¹}`: the base is `2` and the length-rescaling is `2`, since
`2ⁿ ≤ γ(2 n)`. -/
theorem hasExponentialGeodesicGrowth' :
    PresentedGroup.HasExponentialGeodesicGrowth relators letterValue' := by
  refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards with n
  have h := geodesicGrowth_ge n
  calc (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (PresentedGroup.geodesicGrowth relators letterValue' (2 * n) : ℝ) := by
        exact_mod_cast h

/-- **Positive answer to Brönnimann's Question 1 via the sharp enriched family.** Instantiates the
Question 1 packaging with the enriched generating set `S'`. Its only non-core dependency is the
single deep axiom `GuptaFabrykowski.fibFamilyMinimal`. -/
theorem positive_answer' : BronnimannQuestion1.PositiveAnswer :=
  BronnimannQuestion1.positive_answer_of_witness hasExponentialGeodesicGrowth'

end GuptaFabrykowski
