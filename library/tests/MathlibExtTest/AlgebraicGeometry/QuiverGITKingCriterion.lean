/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.QuiverGITKingCriterion

/-! # Identity and zero arrows in King's numerical criterion -/

open MathlibExt.AlgebraicGeometry.QuiverGIT
open WantedExt.AlgebraicGeometry.QuiverGITWanted

private abbrev arrowQuiver : FiniteQuiver where
  Vertex := Fin 2
  Arrow := Unit
  source _ := 0
  target _ := 1

private abbrev dims : arrowQuiver.Vertex → ℕ := fun _ ↦ 1

private def weight : arrowQuiver.Vertex → ℤ := ![-1, 1]

private lemma balanced : dimensionWeight arrowQuiver dims weight = 0 := by
  simp [dimensionWeight, Fin.sum_univ_two, weight, dims]

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

-- Every subrepresentation of the identity arrow has source dimension at most target dimension.
example : CharacterSemistable arrowQuiver dims k weight (fun _ ↦ 1) := by
  apply (king_numerical_criterion arrowQuiver dims k weight balanced _).mpr
  intro W hW
  have h : W 0 ≤ W 1 := by simpa using hW ()
  have hd := Submodule.finrank_mono h
  simp only [subrepresentationWeight, Fin.sum_univ_two]
  change 0 ≤ -1 * (Module.finrank k (W 0) : ℤ) + 1 * (Module.finrank k (W 1) : ℤ)
  rw [neg_one_mul, one_mul, neg_add_eq_sub]
  exact sub_nonneg.mpr (by exact_mod_cast hd)

-- Setting the same arrow to zero admits a subrepresentation of weight minus one.
example : ¬ CharacterSemistable arrowQuiver dims k weight (fun _ ↦ 0) := by
  intro h
  have hs := (king_numerical_criterion arrowQuiver dims k weight balanced _).mp h
  let W : Fin 2 → Submodule k (Fin 1 → k) := ![⊤, ⊥]
  have hn := hs W (fun _ ↦ by simp)
  simp only [subrepresentationWeight, Fin.sum_univ_two] at hn
  change 0 ≤ -1 * (Module.finrank k (⊤ : Submodule k (Fin 1 → k)) : ℤ) +
    1 * (Module.finrank k (⊥ : Submodule k (Fin 1 → k)) : ℤ) at hn
  simp at hn
