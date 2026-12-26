/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.ContinuousMap.SingleCommonZero
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Real.Sqrt

open Set ContinuousMap Filter Topology unitInterval

private def coord : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private lemma sep (A : NonUnitalSubalgebra ℝ C(I, ℝ)) (hc : coord ∈ A) :
    ∀ x y : I, x ≠ y → ∃ f ∈ A, f x ≠ f y := fun _ _ h => ⟨coord, hc, Subtype.val_injective.ne h⟩

-- Subtracting the value at zero from a constant translate recovers an algebra member.
example (A : NonUnitalSubalgebra ℝ C(I, ℝ)) (hz : ∀ f ∈ A, f 0 = 0) {g : C(I, ℝ)}
    (hg : g ∈ Algebra.adjoin ℝ (A : Set C(I, ℝ))) (h : g 0 = 0) : g ∈ A := by
  have hm : g ∈ (Algebra.adjoin ℝ (A : Set C(I, ℝ)) : Set C(I, ℝ)) ∩
      RingHom.ker (evalAlgHom ℝ ℝ (0 : I)).toRingHom := ⟨hg, h⟩
  rwa [adjoin_inter_ker_eval_of_common_zero A 0 hz] at hm

-- A separating algebra can still fail to approximate the constant one.
example (A : NonUnitalSubalgebra ℝ C(I, ℝ)) (hc : coord ∈ A) (hz : ∀ f ∈ A, f 0 = 0) :
    (1 : C(I, ℝ)) ∉ closure (A : Set C(I, ℝ)) := by
  rw [closure_eq_ker_eval_of_separates_of_common_zero A 0 (sep A hc) hz]
  exact one_ne_zero

-- Square root has the required endpoint zero; no polynomial or Lipschitz hypothesis is needed.
example (A : NonUnitalSubalgebra ℝ C(I, ℝ)) (hc : coord ∈ A) (hz : ∀ f ∈ A, f 0 = 0) :
    ∃ F : ℕ → C(I, ℝ), (∀ n, F n ∈ A) ∧
      TendstoUniformly (fun n x => F n x) (fun x : I => Real.sqrt x) atTop := by
  let g : C(I, ℝ) := ⟨fun x => Real.sqrt x, Real.continuous_sqrt.comp continuous_subtype_val⟩
  apply exists_uniform_sequence_of_single_common_zero A 0 (sep A hc) _ g (by simp [g])
  ext x
  constructor
  · intro hx
    exact Subtype.ext (hx coord hc)
  · rintro (rfl : x = 0)
    exact hz
