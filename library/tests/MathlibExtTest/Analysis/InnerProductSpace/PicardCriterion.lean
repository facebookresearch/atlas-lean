/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.PicardCriterion

namespace MathlibExtTest.Analysis.InnerProductSpace.PicardCriterion

open Filter Topology

-- The empty system imposes no summability condition, but the range projection still excludes
-- every nonzero datum.
example (y : ℝ) : (∃ x, (0 : ℝ →L[ℝ] ℝ) x = y) ↔ y = 0 := by
  let e : (∅ : Set ℕ) → ℝ := fun _ => 0
  have ho : Orthonormal ℝ e := orthonormal_subsingleton_iff.mpr fun i => isEmptyElim i
  have h := ContinuousLinearMap.picard_criterion (0 : ℝ →L[ℝ] ℝ) isCompactOperator_zero
    ∅ isLowerSet_empty e e e (fun i => isEmptyElim i) (fun {i} => isEmptyElim i)
    (by simp [cofinite_eq_bot]) ho ho (by simp) (by simp)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) y
  refine h.1.trans ?_
  simp

-- For multiplication by two on the line there is only one mode. Even when three modes are
-- requested, the bounded truncation divides every datum by two and solves the full equation.
example (y : ℝ) : ∃ R : ℝ →L[ℝ] ℝ, (∀ z, R z = z / 2) ∧ 2 * R y = y := by
  classical
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let u : ({0} : Set ℕ) → ℝ := fun _ => 1
  have hI : IsLowerSet ({0} : Set ℕ) := by
    intro a b hab hb
    exact Nat.eq_zero_of_le_zero (hab.trans_eq (Set.mem_singleton_iff.mp hb))
  have hu : Orthonormal ℝ u := orthonormal_subsingleton_iff.mpr fun _ => by simp [u]
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [show Set.range u = {1} from Set.range_const]
    exact Ideal.span_singleton_one
  have hrange : A.range = ⊤ := by
    change ((2 : ℝ) • LinearMap.id (R := ℝ) (M := ℝ)).range = ⊤
    rw [LinearMap.range_smul _ _ two_ne_zero, LinearMap.range_id]
  have hker : A.ker = ⊥ := by
    change ((2 : ℝ) • LinearMap.id (R := ℝ) (M := ℝ)).ker = ⊥
    rw [LinearMap.ker_smul _ _ two_ne_zero, LinearMap.ker_id]
  have h := A.picard_criterion (isCompactOperator_id.smul (2 : ℝ)) _ hI (fun _ => 2) u u
    (fun _ => by norm_num) antitone_const (by simp [cofinite_eq_bot]) hu hu
    (by rw [hspan, hrange]) (by rw [hspan, hker]; simp) (by simp [A])
    (by simp [A, ContinuousLinearMap.adjoint_id]) y
  obtain ⟨R, hR, hp, _⟩ := h.2.2.2 3 (by decide)
  let i : ({0} : Set ℕ) := ⟨0, rfl⟩
  have hF : (Finset.range 3).preimage (fun j : ({0} : Set ℕ) => (j : ℕ))
      Subtype.val_injective.injOn = {i} := by
    ext j
    obtain rfl := Subsingleton.elim i j
    simp [i]
  exact ⟨R, fun z => by simpa [hF, u, Real.inner_apply] using hR z,
    by simpa [A, hF, u, Real.inner_apply] using hp⟩

end MathlibExtTest.Analysis.InnerProductSpace.PicardCriterion
