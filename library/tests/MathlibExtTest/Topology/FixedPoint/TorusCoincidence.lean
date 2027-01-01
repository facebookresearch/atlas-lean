/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FixedPoint.TorusCoincidence
import Mathlib.Tactic

noncomputable section

open TorusCoincidence Matrix Function
open scoped Matrix

namespace TorusCoincidenceTest

private abbrev M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 2]
private abbrev v (k : ℤ) : Fin 2 → ℤ := ![0, k]
private lemma detM : M.det = 4 := by norm_num [M, Matrix.det_fin_two]
private lemma full : M.det ≠ 0 := detM.trans_ne (by decide)

-- The cokernel is not two independent parities. The vertical unit has order four.
private lemma vertical_mod (a b : ℤ) :
    (Submodule.Quotient.mk (v a) : (Fin 2 → ℤ) ⧸ M.toLin'.range) = Submodule.Quotient.mk (v b) ↔
      4 ∣ a - b := by
  rw [Submodule.Quotient.eq]; constructor
  · rintro ⟨z, e⟩; have h₀ := congrFun e 0; have h₁ := congrFun e 1
    simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    exact ⟨-z 0, by linarith⟩
  · rintro ⟨k, hk⟩; refine ⟨![-k, 2 * k], ?_⟩
    funext i; fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; omega

example : Nat.card ((Fin 2 → ℤ) ⧸ M.toLin'.range) = 4 ∧
    (Submodule.Quotient.mk (v 2) : (Fin 2 → ℤ) ⧸ M.toLin'.range) ≠ Submodule.Quotient.mk (v 0) ∧
    (Submodule.Quotient.mk (v 4) : (Fin 2 → ℤ) ⧸ M.toLin'.range) = Submodule.Quotient.mk (v 0) := by
  rw [residue_card M full, detM]; refine ⟨rfl, fun h ↦ ?_, (vertical_mod 4 0).mpr (by decide)⟩
  exact (by decide : ¬ (4 : ℤ) ∣ 2 - 0) ((vertical_mod 2 0).mp h)

-- The actual preimage for the vertical unit is (-1/4,1/2) modulo the integer lattice:
-- 2*(-1/4)+1/2=0 and 2*(1/2)=1. Reading the coordinates in the opposite order fails.
example : (affineRoots M full (Submodule.Quotient.mk (v 1))).val =
    reduce 2 (![-1 / 4, 1 / 2] : Fin 2 → ℝ) := by
  apply affineRoots_at; intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, M, v]

-- Negative degree difference: the first residue maps to -1/3, not to +1/3.
private abbrev negativeThree : Matrix (Fin 1) (Fin 1) ℤ := !![-3]

example (k : ℤ) :
    (affineRoots negativeThree (by norm_num [negativeThree, Matrix.det_fin_one])
      (Submodule.Quotient.mk (fun _ ↦ k))).val 0 = ((-(k : ℝ) / 3 : ℝ) : UnitAddCircle) := by
  rw [affineRoots_at negativeThree _ (fun _ ↦ -(k : ℝ) / 3) (fun _ ↦ k) ?_, reduce_apply]
  intro i; fin_cases i; simp [negativeThree]; ring

private abbrev S : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 0]
private lemma detS : S.det = 0 := by norm_num [S, Matrix.det_fin_two]
private abbrev a : Fin 2 → ℝ := ![0, 1 / 3]
private lemma third_ne : ((1 / 3 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro e; obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp e
  rw [zsmul_eq_mul, mul_one] at hk
  have h₀ : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h₁ : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

-- The unshifted rank-one model has roots on two entire vertical circles.
example (s : ℝ) (i : Fin 2) : model S (reduce 2 (![(i.val : ℝ) / 2, s] : Fin 2 → ℝ)) = 0 := by
  funext j; rw [model_value]; fin_cases j <;> fin_cases i <;>
    norm_num [S, Fin.sum_univ_two, AddCircle.coe_period]

-- Shift the missing coordinate by 1/3 while keeping the first map pointwise fixed.
example (f : C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2))) (u : Fin 2 → ℝ) :
    f (reduce 2 u) ≠ target f S a (reduce 2 u) := by
  intro eq; have e := (target_eq_zero f S a (reduce 2 u)).mp eq; have h := congrFun e (1 : Fin 2)
  change model S (reduce 2 u) 1 + reduce 2 a 1 = 0 at h
  rw [model_value, reduce_apply] at h; apply third_ne
  simpa [S, a, Fin.sum_univ_two] using h

example : (difference (model S) (ContinuousMap.const _ 0)).det = 0 := by
  rw [difference, matrix_model, matrix_const, sub_zero, detS]


-- Compute the lift label at two actual coincidence points on the same singular model.
-- Points on the same indicated circle are Nielsen equivalent, even at different heights;
-- points on different circles are not.
private def point (i : Fin 2) (t : ℝ) : Fin 2 → ℝ := ![(i.val : ℝ) / 2, t]
private def branch (i : Fin 2) (t : ℝ) : Coin (model S) (model 0) := by
  refine ⟨reduce 2 (point i t), ?_⟩; funext j; rw [model_value, model_value]
  fin_cases j <;> fin_cases i <;> norm_num [S, point, Fin.sum_univ_two, AddCircle.coe_period]
private lemma branch_label (i : Fin 2) (t : ℝ) :
    label (modelLift S) (modelLift 0) (branch i t) =
      Submodule.Quotient.mk (![i.val, 0] : Fin 2 → ℤ) := by
  apply label_at (modelLift S) (modelLift 0) _ (point i t) _ rfl
  funext j; change (modelLift S).val (point i t) j - (modelLift 0).val (point i t) j = _
  rw [modelLift_apply, modelLift_apply]; fin_cases j <;> fin_cases i <;>
    norm_num [S, point, Fin.sum_univ_two]

example (s t : ℝ) (i j : Fin 2) :
    Nielsen (model S) (model 0) (branch i s) (branch j t) ↔ i = j := by
  rw [nielsen_iff (modelLift S) (modelLift 0), branch_label, branch_label, Submodule.Quotient.eq]
  constructor
  · rintro ⟨k, hk⟩; have h := congrFun hk 0
    change (difference (model S) (model 0)).mulVec k 0 = _ at h
    rw [difference, matrix_model, matrix_model, sub_zero] at h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S] at h
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  · rintro rfl; simp

-- In dimension zero the determinant of the empty matrix is one. There is precisely a
-- singleton torus, and the fixed-first-map theorem must not return zero in this case.
example (f g : C(UnitAddTorus (Fin 0), UnitAddTorus (Fin 0))) :
    IsLeast {k : ℕ | ∃ h : C(UnitAddTorus (Fin 0), UnitAddTorus (Fin 0)),
      g.Homotopic h ∧ Finite (Coin f h) ∧ Nat.card (Coin f h) = k} 1 := by
  simpa only [Matrix.det_fin_zero, Int.natAbs_one] using minimum_fixed_left f g


-- A nonlinear representative of nonzero determinant can have infinitely many roots.
-- Subtract twice the distance of the first circle coordinate from zero on the first axis.
private abbrev D : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]
private def drift : C(UnitAddTorus (Fin 2), Fin 2 → ℝ) where
  toFun x := ![-2 * ‖x 0‖, 0]
  continuous_toFun := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const.mul (continuous_apply 0).norm
    · exact continuous_const
private def folded : C(UnitAddTorus (Fin 2), UnitAddTorus (Fin 2)) :=
  model D + (reduce 2).comp drift
private lemma model_folded : (model D).Homotopic folded := by
  let H : C(unitInterval × UnitAddTorus (Fin 2), Fin 2 → ℝ) :=
    ⟨fun p ↦ (p.1 : ℝ) • drift p.2, (continuous_subtype_val.comp continuous_fst).smul
      (drift.continuous.comp continuous_snd)⟩
  refine ⟨{toContinuousMap := (model D).comp ContinuousMap.snd + (reduce 2).comp H,
           map_zero_left := ?_, map_one_left := ?_}⟩
  · intro x; funext i; change model D x i + reduce 2 ((0 : ℝ) • drift x) i = _
    rw [zero_smul, reduce_apply]; simp
  · intro x; change model D x + reduce 2 ((1 : ℝ) • drift x) = folded x
    rw [one_smul]; rfl
private lemma arc_root (s : Set.Icc (0 : ℝ) (1 / 2)) :
    folded (reduce 2 (![s.val, 0] : Fin 2 → ℝ)) = 0 := by
  have hs : ‖(s.val : UnitAddCircle)‖ = s.val := by
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by
      rw [abs_of_nonneg s.property.1]; simpa using s.property.2), abs_of_nonneg s.property.1]
  funext i; change model D (reduce 2 _) i + reduce 2 (drift (reduce 2 _)) i = 0
  rw [model_value, reduce_apply]; fin_cases i <;>
    simp [D, drift, Fin.sum_univ_two, reduce_apply, hs]

example : (difference folded (ContinuousMap.const _ 0)).det = 4 ∧
    ∀ s : Set.Icc (0 : ℝ) (1 / 2), folded (reduce 2 (![s.val, 0] : Fin 2 → ℝ)) = 0 := by
  refine ⟨?_, arc_root⟩
  rw [difference, ← matrix_homotopy model_folded, matrix_model, matrix_const, sub_zero]
  norm_num [D, Matrix.det_fin_two]

end TorusCoincidenceTest
