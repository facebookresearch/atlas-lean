/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencyChase

/-! # The chase homomorphism for a finite set of functional dependencies -/

@[expose] public section

namespace Cslib.Databases.FDChase

variable {S : RelationalSchema} {C V : Type*} [LinearOrder V]
variable {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

/-- Given a unique, non-failing outcome among completed sequences, fix one sequence
whose outcome is that successful result. -/
noncomputable def successfulSequence
    (unique : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome)
    (ok : result unique ≠ none) :
    {s : Sequence deps I //
      s.outcome = some ((result unique).get (Option.ne_none_iff_isSome.mp ok))} :=
  ⟨Classical.choose (Classical.choose_spec unique).1,
    (result_eq_outcome unique _).symm.trans (Option.some_get _).symm⟩

/-- **Chase homomorphism of the functional-dependency chase.** For a finite atom set
`I`, finite functional dependencies `deps` and a linear order on variables, suppose
the completed chase sequences have a unique outcome and it is successful. Use
`Sequence.hom` of one fixed successful sequence on all terms, including terms
absent from `I`. Uniqueness concerns the outcome alone.

The finiteness hypothesis on the relation-tagged dependencies is retained to specify
the finite chase problem. Choosing a sequence only requires existence and success.

Source: [M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris,
*Database Theory: Querying Data* (Lemma 10.9 and the following paragraph,
p. 73)][arenas2022databasetheory] (not read; unverified)
-/
noncomputable def hom (_finite : (⋃ R, Sigma.mk R '' deps R).Finite)
    (unique : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome)
    (ok : result unique ≠ none) : C ⊕ V → C ⊕ V :=
  (successfulSequence unique ok).val.hom (successfulSequence unique ok).property

/-- For a finite atom set and finite functional dependencies with a unique successful
outcome, the fixed map takes the input to that result. This is the image identity
`Sequence.map_hom` for the chosen sequence, expressed using `result`. -/
theorem map_hom (finite : (⋃ R, Sigma.mk R '' deps R).Finite)
    (unique : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome)
    (ok : result unique ≠ none) :
    some (mapTerms (hom finite unique ok) I) = result unique := by
  unfold hom
  rw [Sequence.map_hom, Option.some_get]

end Cslib.Databases.FDChase
