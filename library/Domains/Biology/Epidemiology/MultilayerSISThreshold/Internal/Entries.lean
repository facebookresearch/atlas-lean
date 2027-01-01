/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Entries of the multi-layer SIS matrices

For admissible parameters and nonnegative counts `x`, the infection matrix `B F(x)` is nonnegative
and the off-diagonal entries of the linearization `B F(x) - D - L(x)` are at least those of
`B F(x)`. The dispersal matrix `L(x)` has zero row sums.

## Main results

* `linearMatrix_apply_ne`, `linearMatrix_apply_self`: the entries of the linearization.
* `sum_linearMatrix`: the row sums of the linearization.
* `continuousAt_linearMatrix`: continuity of the entry `(a, b)` in the population counts, where
  `x a ≠ 0` and `∑ α, x (α, a.2) ≠ 0`.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Matrix Finset
open WantedExt.Biology.MultilayerSISThresholdWanted

variable {Class Patch : Type*} [Fintype Class] [Fintype Patch] [DecidableEq Class]
  [DecidableEq Patch] {P : Params Class Patch} {x : Class × Patch → ℝ}

/-- The matrix `B F(x)` that gives the force of infection. -/
noncomputable def forceMatrix (P : Params Class Patch) (x : Class × Patch → ℝ) :
    Matrix (Class × Patch) (Class × Patch) ℝ :=
  infectionMatrix P * mixingMatrix x

theorem forceMatrix_apply (a b : Class × Patch) :
    forceMatrix P x a b = if a.2 = b.2 then P.beta a * (x b / ∑ α, x (α, a.2)) else 0 := by
  simp only [forceMatrix, infectionMatrix, Matrix.diagonal_mul, mixingMatrix, mul_ite, mul_zero]

private theorem linearMatrix_eq : linearMatrix P x =
    forceMatrix P x - recoveryMatrix P - dispersalMatrix P x := rfl

theorem field_fst (z : (Class × Patch → ℝ) × (Class × Patch → ℝ)) (a : Class × Patch) :
    (field P z).1 a =
      (linearMatrix P z.2 *ᵥ z.1) a - z.1 a * (forceMatrix P z.2 *ᵥ z.1) a := by
  simp only [field, forceMatrix, Pi.sub_apply, Matrix.mulVec_diagonal]

theorem linearMatrix_apply_ne {a b : Class × Patch} (hab : a ≠ b) :
    linearMatrix P x a b =
      forceMatrix P x a b + if a.1 = b.1 then P.move a.1 b.2 a.2 * x b / x a else 0 := by
  have h2 : a.1 = b.1 → a.2 ≠ b.2 := fun h1 h2 => hab (Prod.ext h1 h2)
  rw [linearMatrix_eq, Matrix.sub_apply, Matrix.sub_apply, recoveryMatrix,
    Matrix.diagonal_apply_ne _ hab, sub_zero]
  by_cases h : a.1 = b.1
  · simp only [dispersalMatrix, h, ite_true, h2 h, ite_false]
    ring
  · simp [dispersalMatrix, h]

theorem linearMatrix_apply_self (a : Class × Patch) :
    linearMatrix P x a a = forceMatrix P x a a - P.recovery a -
      ∑ k ∈ univ.erase a.2, P.move a.1 k a.2 * x (a.1, k) / x a := by
  rw [linearMatrix_eq, Matrix.sub_apply, Matrix.sub_apply, recoveryMatrix,
    Matrix.diagonal_apply_eq]
  simp [dispersalMatrix]

private theorem sum_dispersalMatrix (a : Class × Patch) :
    ∑ b, dispersalMatrix P x a b = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [dispersalMatrix]
  rw [Finset.sum_eq_single a.1 (fun σ _ hσ => by simp [Ne.symm hσ]) (by simp)]
  simp only [ite_true]
  rw [← Finset.add_sum_erase _ _ (mem_univ a.2)]
  simp only [ite_true]
  rw [Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

/-- The row sums of the linearization differ from those of the force of infection by the
recovery rates. -/
theorem sum_linearMatrix (a : Class × Patch) :
    ∑ b, linearMatrix P x a b = ∑ b, forceMatrix P x a b - P.recovery a := by
  simp only [linearMatrix_eq, Matrix.sub_apply, Finset.sum_sub_distrib, sum_dispersalMatrix,
    sub_zero]
  congr 1
  simp [recoveryMatrix, Matrix.diagonal_apply]

/-! ### Signs -/

theorem forceMatrix_nonneg (hP : Admissible P) (hx : ∀ a, 0 ≤ x a) (a b : Class × Patch) :
    0 ≤ forceMatrix P x a b := by
  rw [forceMatrix_apply]
  split_ifs
  · exact mul_nonneg (hP.2.2.1 a).le (div_nonneg (hx b) (Finset.sum_nonneg fun α _ => hx _))
  · exact le_rfl

omit [Fintype Patch] [DecidableEq Class] [DecidableEq Patch] in
theorem sum_patch_pos (hx : ∀ a, 0 ≤ x a) {a : Class × Patch} (ha : 0 < x a) :
    0 < ∑ α, x (α, a.2) :=
  Finset.sum_pos' (fun _ _ => hx _) ⟨a.1, mem_univ _, ha⟩

theorem forceMatrix_pos (hP : Admissible P) (hx : ∀ a, 0 ≤ x a) {a b : Class × Patch}
    (hab : a.2 = b.2) (hb : 0 < x b) : 0 < forceMatrix P x a b := by
  rw [forceMatrix_apply, ite_eq_left hab]
  have := sum_patch_pos hx hb
  rw [← hab] at this
  exact mul_pos (hP.2.2.1 a) (div_pos hb this)

theorem forceMatrix_le_linearMatrix (hP : Admissible P) (hx : ∀ a, 0 ≤ x a)
    {a b : Class × Patch} (hab : a ≠ b) : forceMatrix P x a b ≤ linearMatrix P x a b := by
  rw [linearMatrix_apply_ne hab, le_add_iff_nonneg_right]
  split_ifs with h
  · exact div_nonneg (mul_nonneg (hP.1 a.1 b.2 a.2 fun h2 => hab (Prod.ext h h2.symm)) (hx b))
      (hx a)
  · exact le_rfl

theorem linearMatrix_nonneg (hP : Admissible P) (hx : ∀ a, 0 ≤ x a)
    {a b : Class × Patch} (hab : a ≠ b) : 0 ≤ linearMatrix P x a b :=
  (forceMatrix_nonneg hP hx a b).trans (forceMatrix_le_linearMatrix hP hx hab)

/-- For admissible parameters and nonnegative counts that are positive at two different pairs `a`
and `b`, the entry `(a, b)` of the linearization is positive if `a` and `b` share their patch, or
their class and that class moves from the patch of `b` to the patch of `a` at a positive rate. -/
theorem linearMatrix_pos (hP : Admissible P) (hx : ∀ a, 0 ≤ x a) {a b : Class × Patch}
    (hab : a ≠ b) (ha : 0 < x a) (hb : 0 < x b)
    (h : a.2 = b.2 ∨ a.1 = b.1 ∧ 0 < P.move a.1 b.2 a.2) : 0 < linearMatrix P x a b := by
  rcases h with h | ⟨h1, h2⟩
  · exact (forceMatrix_pos hP hx h hb).trans_le (forceMatrix_le_linearMatrix hP hx hab)
  · rw [linearMatrix_apply_ne hab, ite_eq_left h1]
    exact add_pos_of_nonneg_of_pos (forceMatrix_nonneg hP hx a b)
      (div_pos (mul_pos h2 hb) ha)

/-- For admissible parameters, a nonzero entry `(a, b)` of the linearization at two different pairs
means that `a` and `b` share their patch, or their class and that class moves from the patch of `b`
to the patch of `a` at a positive rate. -/
theorem of_linearMatrix_ne_zero (hP : Admissible P) {a b : Class × Patch} (hab : a ≠ b)
    (h : linearMatrix P x a b ≠ 0) : a.2 = b.2 ∨ a.1 = b.1 ∧ 0 < P.move a.1 b.2 a.2 := by
  by_contra hn
  push Not at hn
  refine h ?_
  rw [linearMatrix_apply_ne hab, forceMatrix_apply, ite_eq_right hn.1, zero_add]
  split_ifs with h1
  · have h2 : P.move a.1 b.2 a.2 = 0 :=
      le_antisymm (hn.2 h1) (hP.1 a.1 b.2 a.2 (Ne.symm hn.1))
    rw [h2, zero_mul, zero_div]
  · rfl

/-! ### Continuity in the population counts -/

theorem continuousAt_forceMatrix {a : Class × Patch} (hN : ∑ α, x (α, a.2) ≠ 0)
    (b : Class × Patch) : ContinuousAt (fun x => forceMatrix P x a b) x := by
  simp only [forceMatrix_apply]
  split_ifs
  · exact continuousAt_const.mul (((continuous_apply b).continuousAt).div
      (continuous_finsetSum _ fun α _ => continuous_apply (α, a.2)).continuousAt hN)
  · exact continuousAt_const

theorem continuousAt_linearMatrix {a : Class × Patch} (hN : ∑ α, x (α, a.2) ≠ 0) (ha : x a ≠ 0)
    (b : Class × Patch) : ContinuousAt (fun x => linearMatrix P x a b) x := by
  have hq : ∀ c : Class × Patch, ∀ r : ℝ,
      ContinuousAt (fun x : Class × Patch → ℝ => r * x c / x a) x := fun c r =>
    (continuousAt_const.mul (continuous_apply c).continuousAt).div
      (continuous_apply a).continuousAt ha
  by_cases hab : a = b
  · subst hab
    simp only [linearMatrix_apply_self]
    refine ((continuousAt_forceMatrix hN a).sub continuousAt_const).sub ?_
    exact tendsto_finsetSum _ fun k _ => hq (a.1, k) _
  · simp only [linearMatrix_apply_ne hab]
    refine (continuousAt_forceMatrix hN b).add ?_
    split_ifs
    · exact hq b _
    · exact continuousAt_const

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
