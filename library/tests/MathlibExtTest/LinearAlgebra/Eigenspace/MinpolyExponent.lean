/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.MinpolyExponent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module LinearMap Matrix Polynomial Module.End

-- Two nilpotent chains of lengths two and one, next to a nonzero eigenvalue. The kernel on
-- the primary component stabilizes at 2, not at its dimension 3. The square does not kill
-- the whole space: the fourth coordinate survives every power.
private abbrev A : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
private abbrev T : End ℚ (Fin 4 → ℚ) := A.mulVecLin

private lemma fourth (k : ℕ) (v : Fin 4 → ℚ) : (T ^ k) v 3 = v 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]; change (A *ᵥ _) 3 = v 3
    simpa [A, mulVec, dotProduct, Fin.sum_univ_succ] using ih

example : (minpoly ℚ T).rootMultiplicity 0 = 2 ∧ T.maxGenEigenspaceIndex 0 = 2 ∧ T ^ 2 ≠ 0 := by
  have he : T.HasEigenvalue 0 := by
    apply hasEigenvalue_of_hasEigenvector (x := ![1, 0, 0, 0])
    apply hasEigenvector_iff.mpr; rw [mem_eigenspace_iff]; constructor <;> decide +kernel
  obtain ⟨hi, hr⟩ := maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly T 0 he
  let v : Fin 4 → ℚ := ![0, 1, 0, 0]
  have hv : v ∈ T.maxGenEigenspace 0 := by
    apply (T.mem_maxGenEigenspace ..).mpr; refine ⟨2, ?_⟩
    simp only [zero_smul, sub_zero]; change A *ᵥ (A *ᵥ v) = 0; decide +kernel
  have upper : (minpoly ℚ T).rootMultiplicity 0 ≤ 2 := by
    apply hr.2; refine ⟨by decide, ?_⟩; intro x hx
    obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace ..).mp hx
    simp only [zero_smul, sub_zero] at hk ⊢
    have hx₃ : x 3 = 0 := (fourth k x).symm.trans (congrFun hk 3)
    change A *ᵥ (A *ᵥ x) = 0
    funext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_succ, hx₃]
  have lo := hr.1.1
  have hne : (minpoly ℚ T).rootMultiplicity 0 ≠ 1 := by
    intro h; have hh := hr.1.2 v hv; rw [h, pow_one, zero_smul, sub_zero] at hh
    exact (by decide +kernel : A *ᵥ v ≠ 0) hh
  have eqn : (minpoly ℚ T).rootMultiplicity 0 = 2 := by omega
  refine ⟨eqn, hi.trans eqn, fun h => ?_⟩
  have q := fourth 2 ![0, 0, 0, 1]; norm_num [h] at q

-- Multiplication by X on Q[X]/(X * (X² + 1)) has a nonsplit minimal polynomial.
-- Its 0-primary component is already killed by the first power.
private noncomputable abbrev p : ℚ[X] := (X - C 0) * (X ^ 2 + 1)
private abbrev R := AdjoinRoot p
private noncomputable abbrev S : End ℚ R := Algebra.lmul ℚ R (AdjoinRoot.root p)

example : S.maxGenEigenspaceIndex 0 = 1 ∧ ∀ v ∈ S.maxGenEigenspace 0, S v = 0 := by
  have hq : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity; decide
  have hp : p.Monic := (monic_X_sub_C 0).mul hq
  have := hp.finite_adjoinRoot
  have hm : minpoly ℚ S = p := by
    rw [show minpoly ℚ S = minpoly ℚ (AdjoinRoot.root p) from
      minpoly.algHom_eq (Algebra.lmul ℚ R) Algebra.lmul_injective _]
    simpa only [hp.leadingCoeff, inv_one, map_one, mul_one] using AdjoinRoot.minpoly_root hp.ne_zero
  have he : S.HasEigenvalue 0 := hasEigenvalue_iff_isRoot.mpr (by rw [hm]; simp [p, IsRoot])
  obtain ⟨hi, hr⟩ := maxGenEigenspaceIndex_eq_rootMultiplicity_minpoly S 0 he
  have hm₀ : (minpoly ℚ S).rootMultiplicity 0 = 1 := by
    rw [hm, show p = _ from rfl, rootMultiplicity_mul hp.ne_zero, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero (by simp [IsRoot] : ¬(X ^ 2 + 1 : ℚ[X]).IsRoot 0), add_zero]
  refine ⟨hi.trans hm₀, fun v hv => ?_⟩
  simpa [hm₀] using hr.1.2 v hv
