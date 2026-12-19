/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependenceMarginal

/-! # Tests for the marginals of PCWT laws -/

namespace MathlibExtTest.Probability.RecursiveIndependenceMarginal

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RecursiveIndependence

-- In the block `{0, 1}` of `Fin 3`, the independence of its two coordinates under the marginal
-- law is the independence of coordinates `0` and `1` under the joint law.
example (μ : Measure (Fin 3 → Bool)) [IsProbabilityMeasure μ] :
    BlockCI (μ.map ({0, 1} : Finset (Fin 3)).restrict) {⟨0, by simp⟩} {⟨1, by simp⟩} ∅ ↔
      BlockCI μ {0} {1} ∅ := by
  rw [blockCI_map_restrict_iff (E := fun _ => Bool)]
  simp

-- A context transfers too: in the block `{0, 1, 3}` of `Fin 4`, conditioning on coordinate `3`
-- of the marginal law is conditioning on coordinate `3` of the joint law. Coordinate `2`, which
-- the marginal law forgets, plays no part.
example (μ : Measure (Fin 4 → Bool)) [IsProbabilityMeasure μ] :
    BlockCI (μ.map ({0, 1, 3} : Finset (Fin 4)).restrict) {⟨0, by simp⟩} {⟨1, by simp⟩}
      {⟨3, by simp⟩} ↔ BlockCI μ {0} {1} {3} := by
  rw [blockCI_map_restrict_iff (E := fun _ => Bool)]
  simp

-- Positivity with respect to counting measure is a real constraint: a law with an empty cell is
-- not PCWT with respect to counting measure.
example : ¬ IsPCWT (Measure.dirac (fun _ : Fin 2 => true)) (fun _ => Measure.count) := by
  rw [isPCWT_count_iff]
  rintro ⟨h, -⟩
  exact h (fun _ => false) (by simp [funext_iff])

-- On a product of one-point coordinates every block statement holds, so the hypotheses of
-- `isPCWT_marginal` are satisfiable.
private noncomputable abbrev unitLaw := Measure.pi (fun _ : Fin 3 => Measure.dirac PUnit.unit)

private theorem unitCI (A B S : Finset (Fin 3)) : BlockCI unitLaw A B S := by
  have eq : A.restrict (π := fun _ : Fin 3 => PUnit) = fun _ => fun _ => PUnit.unit :=
    Subsingleton.elim _ _
  unfold BlockCI
  split
  · rw [eq]; exact indepFun_const_left _ _
  · rw [eq]; exact condIndepFun_const_left (μ := unitLaw) _ _

private theorem unitPCWT : IsPCWT unitLaw (fun _ => Measure.count) :=
  (isPCWT_count_iff _).2 ⟨fun x => by simp [unitLaw],
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => unitCI .., fun _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl (unitCI ..)⟩⟩

example (K : Finset (Fin 3)) : IsPCWT (unitLaw.map K.restrict) (fun _ => Measure.count) :=
  isPCWT_marginal unitLaw unitPCWT K

end MathlibExtTest.Probability.RecursiveIndependenceMarginal
