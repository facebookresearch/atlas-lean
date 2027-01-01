/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StructalNewton
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-! # Newton steps on actual one-atom STRUCTAL alignments -/

@[expose] public section

open scoped RealInnerProductSpace

namespace DomainsTest.Biology.ComputationalBiology.StructalNewton

open Cslib.Algorithms.Lean
open Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
open Domains.Biology.ComputationalBiology.StructalNewton
open MathlibExt.Analysis.Optimization.LowOrderValue
open MathlibExt.Geometry.Euclidean.ProperMotion

private def singlePair : Correspondence 1 1 :=
  ⟨[(some 0, some 0)], by unfold IsAlignment; decide⟩

private noncomputable def settings : Safeguards :=
  ⟨1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem singlePair_branch (P Q : Position) :
    branch [P] [Q] Pose.identity singlePair = negPair Pose.identity P Q := by
  funext x
  simp [branch, Domains.Biology.ComputationalBiology.LOVOStructuralAlignment.negStructalScore,
    dpScores, structalScore, singlePair, matchScore, gapCount, gapCountAux, negPair]

private theorem only_singlePair_shapes : ∀ A : Correspondence 1 1,
    A.1 = [(some 0, some 0)] ∨
      A.1 = [(some 0, none), (none, some 0)] ∨ A.1 = [(none, some 0), (some 0, none)] := by
  decide

private theorem singlePair_active (P Q : Position) :
    singlePair ∈ activeMin (branch [P] [Q] Pose.identity) 0 := by
  let f := branch [P] [Q] Pose.identity
  obtain ⟨B, hB⟩ := exists_mem_activeMin f (0 : Parameters)
  change f singlePair 0 = lovoMin f 0
  have he : f B 0 = lovoMin f 0 := hB
  refine le_antisymm ?_ (lovoMin_le f 0 singlePair)
  rw [← he]
  rcases only_singlePair_shapes B with h | h | h
  · exact le_of_eq (congrArg (fun A : Correspondence 1 1 => f A 0) (Subtype.ext h.symm))
  · have hk : f B 0 = 20 := by
      change -(structalScore [P] [Q] (displacement Pose.identity 0) B.1) = _
      norm_num [structalScore, h, matchScore, gapCount, gapCountAux]
    rw [hk]
    change branch [P] [Q] Pose.identity singlePair 0 ≤ 20
    rw [singlePair_branch]
    unfold negPair
    linarith [pairScore_pos (dist P (displacement Pose.identity 0 Q))]
  · have hk : f B 0 = 20 := by
      change -(structalScore [P] [Q] (displacement Pose.identity 0) B.1) = _
      norm_num [structalScore, h, matchScore, gapCount, gapCountAux]
    rw [hk]
    change branch [P] [Q] Pose.identity singlePair 0 ≤ 20
    rw [singlePair_branch]
    unfold negPair
    linarith [pairScore_pos (dist P (displacement Pose.identity 0 Q))]

private theorem displacement_origin (x : Parameters) :
    displacement Pose.identity x 0 = translationIncrement x := by
  simp [displacement_apply, Pose.identity]

private theorem translation_axis (t : ℝ) :
    translationIncrement (t • EuclideanSpace.single 3 (1 : ℝ)) =
      t • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i <;> norm_num [translationIncrement, EuclideanSpace.single, PiLp.single_apply,
    PiLp.smul_apply]

private noncomputable abbrev motionResidual :=
  Domains.Biology.ComputationalBiology.StructalNewton.residual

-- At coincident atoms, the active real branch has zero gradient and the actual step stops.
example : safeguardedStep [0] [0] Pose.identity singlePair settings (singlePair_active 0 0) = none := by
  apply (safeguardedStep_none _ _ _ _ _ _).1.mpr
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, singlePair_branch, fderiv_negPair, fderiv_pairDenominator]
  have hr : Domains.Biology.ComputationalBiology.StructalNewton.residual Pose.identity 0 0 0 = 0 := by
    simp [Domains.Biology.ComputationalBiology.StructalNewton.residual, displacement_origin]
  rw [hr]
  simp

private noncomputable def target : Position := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def moveX : Parameters := EuclideanSpace.single 3 (1 : ℝ)

private theorem translated_residual_derivative :
    fderiv ℝ (motionResidual Pose.identity target 0) 0 moveX = -target := by
  have he : (fun t : ℝ => motionResidual Pose.identity target 0 (t • moveX)) =
      fun t => target - t • target := by
    funext t
    change target - displacement Pose.identity (t • moveX) (0 : Position) = _
    rw [displacement_origin, moveX, translation_axis, target]
  have hℓ : HasDerivAt (fun t : ℝ => t • moveX) moveX 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const moveX
  have hr : DifferentiableAt ℝ (motionResidual Pose.identity target 0) 0 :=
    (differentiableAt_const target).sub
      ((contDiff_displacement (n := 1) Pose.identity 0).differentiable_one 0)
  have h := hr.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ (zero_smul ℝ moveX).symm
  have h' : HasDerivAt (fun t : ℝ => target - t • target) (-target) 0 := by
    change HasDerivAt ((fun _ : ℝ => target) - fun t : ℝ => t • target) (-target) 0
    simpa only [zero_sub, one_smul, id_eq] using
      (hasDerivAt_const (0 : ℝ) target).sub ((hasDerivAt_id (0 : ℝ)).smul_const target)
  change HasDerivAt (fun t : ℝ => motionResidual Pose.identity target 0 (t • moveX)) _ _ at h
  rw [he] at h
  exact h.unique h'

private theorem displaced_gradient_ne :
    gradient (branch [target] [0] Pose.identity singlePair) 0 ≠ 0 := by
  intro h
  have he : fderiv ℝ (branch [target] [0] Pose.identity singlePair) 0 moveX = 0 := by
    rw [← inner_gradient_left, h]
    simp
  have hr : Domains.Biology.ComputationalBiology.StructalNewton.residual
      Pose.identity target 0 0 = target := by
    simp [Domains.Biology.ComputationalBiology.StructalNewton.residual, displacement_origin]
  rw [singlePair_branch, fderiv_negPair, fderiv_pairDenominator,
    translated_residual_derivative, hr, inner_neg_right, real_inner_self_eq_norm_sq] at he
  have ht : ‖target‖ = 1 := by simp [target]
  rw [ht] at he
  have hn : 0 < pairDenominator Pose.identity target 0 0 := by
    unfold pairDenominator; positivity
  have hneg : 20 * (2 * -(1 : ℝ) ^ 2 / 2.24 ^ 2) /
      pairDenominator Pose.identity target 0 0 ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact (ne_of_lt hneg) he

-- A translated one-atom match yields an actual accepted step of strictly better envelope value.
example : ∃ z, safeguardedStep [target] [0] Pose.identity singlePair settings
      (singlePair_active target 0) = some z ∧
    lovoMin (branch [target] [0] Pose.identity) (z.length • z.direction) <
      lovoMin (branch [target] [0] Pose.identity) 0 := by
  obtain ⟨z, hz, _, _, _, _, _, _, _, _, _, hd⟩ :=
    safeguardedStep_some _ _ _ _ _ (singlePair_active target 0) displaced_gradient_ne
  exact ⟨z, hz, hd⟩

end DomainsTest.Biology.ComputationalBiology.StructalNewton
