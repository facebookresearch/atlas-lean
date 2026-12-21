/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! Boundary examples for absorbed forward trajectories and integral objectives. -/

open Set MeasureTheory Domains.Biology.CancerGenomics.GompertzSurfaceLoss
open Domains.Biology.CancerGenomics.GompertzSurfaceDynamics

namespace DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamics

-- Equality in the boundary condition is allowed. This checks the actual augmented field.
example : growth 1 (Real.exp 2) 1 1 - 1 * 1 = 0 := by simp [growth]; norm_num

-- With negative net rate the signed root at time 3 log 4 is -1/2, past its first zero
-- at time 3 log 2. Cubing without truncating would give a negative volume.
example : rootProfile (-1) 1 1 (3 * Real.log 4) = -(1 / 2) ∧
    (max 0 (rootProfile (-1) 1 1 (3 * Real.log 4))) ^ 3 = 0 := by
  have h : rootProfile (-1) 1 1 (3 * Real.log 4) = -(1 / 2) := by
    rw [rootProfile, show -1 * (3 * Real.log 4) / 3 = -Real.log 4 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h]; norm_num

-- For positive net rate, the positive threshold is an equilibrium and its two neighbouring
-- test points have opposite drift. Here κ/r=2, so the threshold is 8, not 2.
example : earlyGrowth 1 2 1 = -1 ∧ earlyGrowth 1 2 8 = 0 ∧ earlyGrowth 1 2 27 = 9 := by
  have h (a : ℝ) (ha : 0 ≤ a) : (a ^ 3) ^ (2 / 3 : ℝ) = a ^ 2 := by
    rw [← Real.rpow_natCast_mul ha]; norm_num
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  norm_num at h₂ h₃
  norm_num [earlyGrowth, h₂, h₃]

-- A positive input need not decrease on the instantaneous jump, but the early phase always
-- starts precisely at the residual produced by that jump.
example : (max 0 (rootProfile (-1) 2 (resection (1 / 2) 1 1) 0)) ^ 3 = 3 / 2 := by
  rw [absorbedProfile_resection_zero (by norm_num) (by norm_num) (by norm_num)]
  norm_num [resection]

-- Zero sensitivity makes the entire interval a tie, even with unused budget.
example (T : ℝ) (u : ℝ → ℝ) : terminalVolume T 2 (sensitivity 0 0 1) u = 2 := by
  simp [sensitivity, terminalVolume]

/-- With unit capacity and half-unit budget, a constant intermediate control minimizes the
terminal state for constant unit sensitivity; it is not bang–bang. -/
public theorem intermediateControlOnTie :
    AdmissibleControl 1 1 (1 / 2) (fun _ ↦ 1 / 2) ∧
      IsMinOn (terminalVolume 1 1 (fun _ ↦ 1))
        {w | AdmissibleControl 1 1 (1 / 2) w} (fun _ ↦ 1 / 2) := by
  have hi : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hs : (∫ _ : ℝ in Icc 0 1, (1 / 2 : ℝ)) = 1 / 2 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  apply constantWeight_minimizes (by norm_num) (by norm_num) _ hs
  exact ⟨hi, Filter.Eventually.of_forall (fun _ ↦ ⟨by norm_num, by norm_num⟩), hs.le⟩

-- With capacity one and budget two on a unit interval, using the cap everywhere is
-- feasible and optimal for any nonnegative continuous weight. The budget need not bind.
example (ψ : ℝ → ℝ) (hc : ContinuousOn ψ (Icc 0 1)) (hψ : ∀ t ∈ Icc 0 1, 0 ≤ ψ t) :
    AdmissibleControl 1 1 2 (fun _ ↦ 1) ∧ ∀ u, AdmissibleControl 1 1 2 u →
      terminalVolume 1 1 ψ (fun _ ↦ 1) ≤ terminalVolume 1 1 ψ u :=
  constantCap_minimizes (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hψ

-- At the first contact the clipped volume, not necessarily the signed root, has derivative
-- zero. The two one-sided derivatives agree at the seam between the two branches.
example : HasDerivAt (fun w : ℝ ↦ (max 0 w) ^ 3) 0 0 := by
  have hL : HasDerivWithinAt (fun w : ℝ ↦ (max 0 w) ^ 3) 0 (Iic 0) 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ le_rfl
    intro w hw
    simp [max_eq_left hw]
  have hR : HasDerivWithinAt (fun w : ℝ ↦ (max 0 w) ^ 3) 0 (Ici 0) 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ w ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    apply hd.hasDerivWithinAt.congr_of_mem _ le_rfl
    exact fun w hw ↦ by simp [max_eq_right hw]
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

-- With zero surface loss and negative net rate a positive volume remains positive at every
-- finite time; the finite-extinction time with κ in its denominator does not apply.
example (t : ℝ) : 0 < (max 0 (rootProfile (-1) 0 1 t)) ^ 3 := by
  simp [rootProfile, max_eq_right (Real.exp_pos _).le, Real.exp_pos]

-- At r=0 the totalized formula is constant in time, but the real field at v=1 need not vanish.
example (t : ℝ) : rootProfile 0 1 1 t = 1 ∧ earlyGrowth 0 1 1 = -1 := by
  simp [rootProfile, earlyGrowth]

-- Two measurable controls have actual trajectories with the same initial state 2. With
-- constant sensitivity 1, the zero control leaves it unchanged; control 1 yields strict decay.
example : IsControlledState 1 2 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2) ∧
    IsControlledState 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ 2 * Real.exp (-t)) ∧
    2 * Real.exp (-1) < (2 : ℝ) := by
  refine ⟨⟨rfl, contDiffOn_const.absolutelyContinuousOnInterval, ?_⟩,
    ⟨by simp, ?_, ?_⟩, ?_⟩
  · exact Filter.Eventually.of_forall fun t ↦ by simpa using hasDerivAt_const t (2 : ℝ)
  · apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa using ((hasDerivAt_id' t).neg.exp.const_mul (2 : ℝ))
  · nlinarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]

-- The totalized formulas have defined values at zero volume and zero period. These values
-- are not per-volume balance laws or a positive period for the model.
example (r K loss α β t : ℝ) : surfaceRate r K loss 0 = -loss ∧ sensitivity α β 0 t = α := by
  simp [surfaceRate, sensitivity]

-- A total Bochner integral is zero for a nonintegrable integrand. The extended objective
-- therefore returns the initial volume, not the terminal state of an admissible ODE.
example {T v₀ : ℝ} {ψ u : ℝ → ℝ} (h : ¬ IntegrableOn (fun t ↦ ψ t * u t) (Icc 0 T)) :
    terminalVolume T v₀ ψ u = v₀ := by
  simp [terminalVolume, integral_undef h]

-- A zero trajectory is allowed even at the initial time and after absorption in either field.
example (r K loss κ a : ℝ) : IsForwardVolume (growth r K loss) a (fun _ ↦ 0) ∧
    IsForwardVolume (earlyGrowth r κ) a (fun _ ↦ 0) := by
  constructor <;> intro t ht <;> refine ⟨le_rfl, ?_⟩ <;>
    simpa [growth, earlyGrowth, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Ici a)

-- At positive initial volume and zero surface loss the whole exponential path solves the IVP,
-- including its right derivative at `a`, regardless of the sign of `r`.
example {v₀ : ℝ} (hv : 0 < v₀) (r a : ℝ) :
    IsForwardVolume (earlyGrowth r 0) a (fun t ↦ v₀ * Real.exp (r * (t - a))) := by
  intro t ht
  refine ⟨(mul_pos hv (Real.exp_pos _)).le, ?_⟩
  have hd := (((hasDerivAt_id' t).sub_const a).const_mul r).exp.const_mul v₀
  apply hd.hasDerivWithinAt.congr_deriv
  unfold earlyGrowth
  ring

end DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamics
