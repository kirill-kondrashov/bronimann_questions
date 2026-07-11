import Groups.GuptaFabrykowskiGroup

namespace BronnimannQuestion1

open PresentedGroup

/-!
# Brönnimann's Question 1

> Does the Gupta–Fabrykowski group have exponential geodesic growth for some generating set?

Unlike Question 3, Question 1 is *open*. This module lays out the target statement and the
reduction toward a positive answer, following the structure of `Groups.BronnimannQuestion3`.

The group is fixed — it is the Gupta–Fabrykowski group `GF` of
`Groups.GuptaFabrykowskiGroup` — and the existential quantifier ranges over the finite generating
set, matching Brönnimann's phrasing "for some generating set".

* `positive_answer_of_witness` is fully internal: any finite generating set of `GF` exhibiting
  exponential geodesic growth yields a positive answer. It depends only on the core axioms.
* `positive_answer` instantiates the packaging with the standard generating set
  `S = {a, a², b, b²}`. Its only non-core dependency is the single deep axiom
  `GuptaFabrykowski.standardGeodesicFamily`, isolating the mathematical content of Question 1.
-/

/-- Formal statement of a positive answer to Brönnimann's Question 1: the Gupta–Fabrykowski group
admits some finite generating set with respect to which its geodesic growth is exponential. -/
def PositiveAnswer : Prop :=
  ∃ (β : Type) (_ : Fintype β) (letterValue : β → GuptaFabrykowski.Group),
    HasExponentialGeodesicGrowth GuptaFabrykowski.relators letterValue

/-- Any concrete finite generating set of the Gupta–Fabrykowski group with exponential geodesic
growth yields a positive answer to Question 1. This packaging theorem is fully local and depends
only on the core axioms. -/
theorem positive_answer_of_witness
    {β : Type} [Fintype β] {letterValue : β → GuptaFabrykowski.Group}
    (hExp : HasExponentialGeodesicGrowth GuptaFabrykowski.relators letterValue) :
    PositiveAnswer :=
  ⟨β, inferInstance, letterValue, hExp⟩

/-- Positive answer to Brönnimann's Question 1, instantiated with the standard generating set
`S = {a, a², b, b²}` of the Gupta–Fabrykowski group.

Its axiom dependencies are the core axioms `propext`, `Quot.sound`, `Classical.choice` together
with the single remaining deep axiom `GuptaFabrykowski.standardGeodesicFamily` — the assertion
that `GF` admits an exponential family of geodesics for the standard generating set. Discharging
that axiom (Brönnimann's Question 1) makes this an unconditional theorem in the strict sense. -/
theorem positive_answer : PositiveAnswer :=
  positive_answer_of_witness GuptaFabrykowski.hasExponentialGeodesicGrowth

end BronnimannQuestion1
