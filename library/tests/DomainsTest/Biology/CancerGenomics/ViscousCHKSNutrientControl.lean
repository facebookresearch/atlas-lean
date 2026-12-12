/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the viscous Cahn–Hilliard–Keller–Segel nutrient control model.

* The logarithmic potential vanishes at `0` and is even.
* `timeTrace` at time `0` is the initial value.
* Under `ControlBox.Assumptions` both bounds of a control box are admissible controls, and under
  `CostData.Assumptions` the cost is nonnegative.
* `fieldSub` subtracts every witness.
* Non-vacuity. The model on the unit disc with `T = τ = m = 1`, `γ = 0`, `c₀ = 2` and
  `φ₀ = σ₀ = 0` satisfies `Model.Assumptions`, and the zero state is a solution for the control
  `u = 0` (`Model.IsSolution`): the hypotheses of the wanted theorem hold together and its
  solution notion is inhabited. The witness is degenerate: data, control and state are `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ViscousCHKSNutrientControl

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultispeciesCHKS (CylField IsSmoothBoundedDomain cyl
  isSmoothBoundedDomain_ball linfL2Norm memSobolev_const memW_const volume_cyl_lt_top)
open Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl

theorem logPotential_zero (c₀ : ℝ) : logPotential c₀ 0 = 0 := by
  simp [logPotential]

theorem logPotential_neg (c₀ r : ℝ) : logPotential c₀ (-r) = logPotential c₀ r := by
  simp only [logPotential, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem timeTrace_zero (w : CylField) (w₀ : E 2 → ℝ) (x : E 2) : timeTrace w w₀ 0 x = w₀ x := by
  simp [timeTrace]

theorem umin_mem_admissibleControls {M : Model} {B : ControlBox} (hB : B.Assumptions M) :
    B.umin ∈ M.admissibleControls B :=
  ⟨hB.umin_memLp, hB.le.mono fun _ hz => ⟨le_rfl, hz⟩⟩

theorem umax_mem_admissibleControls {M : Model} {B : ControlBox} (hB : B.Assumptions M) :
    B.umax ∈ M.admissibleControls B :=
  ⟨hB.umax_memLp, hB.le.mono fun _ hz => ⟨hz, le_rfl⟩⟩

theorem cost_nonneg {M : Model} {c : CostData} (hc : c.Assumptions M) (u : ℝ × E 2 → ℝ)
    (S : State) : 0 ≤ M.cost c u S := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  unfold Model.cost
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    refine mul_nonneg (div_nonneg ?_ h2) (integral_nonneg fun _ => sq_nonneg _)
  exacts [hc.α₁_nonneg, hc.α₂_nonneg, hc.α₃_nonneg, hc.α₄_nonneg, hc.α₅_nonneg]

theorem fieldSub_witnesses (w w' : CylField) :
    (fieldSub w w').val = w.val - w'.val ∧ (fieldSub w w').dx = w.dx - w'.dx ∧
      (fieldSub w w').dt = w.dt - w'.dt ∧ (fieldSub w w').dtdx = w.dtdx - w'.dtdx :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem deriv_logPotential_zero (c₀ : ℝ) : deriv (logPotential c₀) 0 = 0 := by
  have h : (fun r => logPotential c₀ (-r)) = logPotential c₀ := funext (logPotential_neg c₀)
  have h2 := deriv_comp_neg (f := logPotential c₀) (x := 0)
  rw [h, neg_zero] at h2
  linarith

/-- The test model: the unit disc, `T = τ = m = 1`, `γ = 0`, `c₀ = 2` and `φ₀ = σ₀ = 0`. -/
noncomputable def testModel : Model where
  Ω := Metric.ball 0 1
  T := 1
  τ := 1
  m := 1
  γ := fun _ => 0
  c₀ := 2
  φ₀ := fun _ => 0
  σ₀ := fun _ => 0

/-- The zero state `(φ, μ, σ) = (0, 0, 0)`. -/
noncomputable def zeroState : State where
  φ := CylField.const 0
  μ := CylField.const 0
  σ := CylField.const 0

theorem testModel_assumptions : testModel.Assumptions where
  domain := isSmoothBoundedDomain_ball 0 one_pos
  connected := (convex_ball (0 : E 2) 1).isConnected (Metric.nonempty_ball.2 one_pos)
  T_pos := one_pos
  τ_pos := one_pos
  m_pos := one_pos
  γ_contDiff := contDiff_const
  γ_sup_lt := ⟨0, one_pos, fun _ => by simp [testModel]⟩
  fderiv_γ_bounded := ⟨0, fun _ => by simp [testModel]⟩
  iteratedFDeriv_γ_bounded := ⟨0, fun _ => by
    simp [testModel, iteratedFDeriv_const_of_ne (n := 2) two_ne_zero]⟩
  c₀_gt := by norm_num [testModel]
  φ₀_memH3 := memSobolev_const Metric.isBounded_ball 3 2 0
  φ₀_memW := memW_const Metric.isBounded_ball 0
  φ₀_lt_one := by simp [testModel]
  σ₀_memV := memSobolev_const Metric.isBounded_ball 1 2 0
  σ₀_memLinfty := MemLp.zero'
  σ₀_nonneg := ae_of_all _ fun _ => le_rfl

theorem linfL2Norm_zero (Ω : Set (E 2)) (T : ℝ) : linfL2Norm Ω T (fun _ => 0) = 0 := by
  simpa [linfL2Norm] using
    (essSup_const_bot : essSup (fun _ : ℝ => (⊥ : ℝ≥0∞)) (volume.restrict (Ioo 0 T)) = ⊥)

theorem zeroState_isSolution : testModel.IsSolution (fun _ => 0) zeroState := by
  have hΩ : Bornology.IsBounded testModel.Ω := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (cyl testModel.Ω testModel.T)) :=
    isFiniteMeasure_restrict.2 (volume_cyl_lt_top hΩ _).ne
  have hlinf : LinfL2Bound testModel.Ω testModel.T ⊤ (fun _ => 0) :=
    ⟨aestronglyMeasurable_const, by simp [linfL2Norm_zero], le_top⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ae_of_all _ fun _ => le_rfl, ?_⟩
  · exact ⟨CylField.const_hasSpaceDerivs 3 0, CylField.const_spaceLinfL2 hΩ 3 0,
      CylField.const_neumannOn 0, CylField.const_spaceLp hΩ 2 2 0,
      CylField.const_hasTimeDeriv hΩ 0, CylField.const_timeSpaceL2 hΩ 2 0,
      fun _ _ => by simp [dtField, zeroState, CylField.const], hlinf, fun _ _ => hlinf⟩
  · exact ⟨CylField.const_hasSpaceDerivs 2 0, CylField.const_spaceLinfL2 hΩ 2 0,
      CylField.const_neumannOn 0⟩
  · refine ⟨CylField.const_hasTimeDeriv hΩ 0, ⟨MemLp.zero', le_top⟩, ?_,
      CylField.const_hasSpaceDerivs 2 0, CylField.const_spaceLp hΩ 2 2 0,
      CylField.const_neumannOn 0, MemLp.zero', le_top⟩
    intro m _ t _
    simp only [zeroState, CylField.const, ite_self, sub_self]
    exact ⟨MemLp.zero', le_top, by simpa using tendsto_const_nhds⟩
  · simp [zeroState, CylField.const]
  · intro v Dv _
    refine ae_of_all _ fun t => ?_
    simp [zeroState, testModel, CylField.const, CylField.gradDot, Model.F,
      deriv_logPotential_zero]

end DomainsTest.Biology.CancerGenomics.ViscousCHKSNutrientControl
