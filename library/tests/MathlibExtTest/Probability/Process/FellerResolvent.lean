/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.FellerResolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The discounted resolvent of the deterministic contraction of the unit interval -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
open MathlibExt.Probability.PositiveOperatorKernel
open MathlibExt.Analysis.PDE.SemilinearFlow (IsC0Semigroup)

local notation "V" => C(unitInterval, ℝ)

private noncomputable def flow (t : ℝ≥0) : C(unitInterval, unitInterval) where
  toFun x := ⟨exp (-(t : ℝ)) * x.val, mul_nonneg (exp_pos _).le x.2.1,
    (mul_le_of_le_one_left x.2.1 (exp_le_one_iff.mpr (neg_nonpos.mpr t.2))).trans x.2.2⟩
  continuous_toFun := by fun_prop

private noncomputable def transOp (t : ℝ≥0) : V →P[ℝ] V where
  toPositiveLinearMap := { (ContinuousMap.compCLM ℝ ℝ (flow t)).toLinearMap with
    monotone' := fun _ _ h x ↦ h (flow t x) }
  cont := (ContinuousMap.compCLM ℝ ℝ (flow t)).continuous

private lemma flow_add (s t : ℝ≥0) (x : unitInterval) : flow (s + t) x = flow t (flow s x) := by
  apply Subtype.ext
  change exp (-((s + t : ℝ≥0) : ℝ)) * x.val = exp (-t : ℝ) * (exp (-s : ℝ) * x.val)
  rw [NNReal.coe_add, neg_add, exp_add]; ring

-- For X_t = exp(-t) X_0 and f(x) = x, the rate-one resolvent is x/2 rather than x.
-- The second discount in the resulting process comes from the motion of the state.
example (P : Measure unitInterval) [IsProbabilityMeasure P] :
    Supermartingale (fun (t : ℝ≥0) (x : unitInterval) ↦ exp (-2 * t) * (x : ℝ) / 2)
      (Filtration.natural (fun t ↦ (flow t : unitInterval → unitInterval))
        (fun t ↦ (flow t).continuous.stronglyMeasurable)) P := by
  let X := fun t ↦ (flow t : unitInterval → unitInterval)
  let hX := fun t ↦ (flow t).continuous.stronglyMeasurable
  let F := Filtration.natural X hX
  let f : V := ⟨Subtype.val, continuous_subtype_val⟩
  have hunit (t) : transOp t 1 = 1 := rfl
  have hc (t g) : ‖transOp t g‖ ≤ ‖g‖ :=
    ((transOp t g).norm_le (norm_nonneg _)).mpr (fun x ↦ g.norm_coe_le_norm (flow t x))
  have hsem : IsC0Semigroup fun t ↦ (transOp t).toContinuousLinearMap := by
    apply IsC0Semigroup.of_continuous
    · ext g x; change g (flow 0 x) = g x; congr 1; apply Subtype.ext; simp [flow]
    · intro s t; ext g x; exact congrArg g (flow_add s t x)
    · intro g; apply ContinuousMap.continuous_of_continuous_uncurry
      exact g.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hmarkov (s t : ℝ≥0) (g : V) : P[fun x ↦ g (X (s + t) x) | F s] =ᵐ[P]
      fun x ↦ ∫ y, g y ∂markovKernelOfPositiveOperator (transOp t) (hunit t) (X s x) := by
    have he : (fun x ↦ g (X (s + t) x)) = fun x ↦ transOp t g (X s x) :=
      funext fun x ↦ congrArg g (flow_add s t x)
    rw [he, condExp_of_stronglyMeasurable (F.le s)
      ((transOp t g).continuous.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural hX s))]
    · exact ae_of_all _ fun x ↦ (integral_markovKernelOfPositiveOperator ..).symm
    · exact ((transOp t g).continuous.comp (flow s).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  obtain ⟨hi, _, _, hY⟩ := discounted_resolvent_supermartingale P transOp hunit hsem hc
    X hX hmarkov one_pos f (fun x ↦ x.2.1)
  let H := fun u : ℝ ↦ exp (-1 * u) • transOp u.toNNReal f
  have hR (x : unitInterval) : (∫ u in Ioi (0 : ℝ), H u) x = (x : ℝ) / 2 := by
    rw [ContinuousMap.integral_apply hi]
    calc _ = ∫ u in Ioi (0 : ℝ), exp (-2 * u) * (x : ℝ) := by
             apply setIntegral_congr_fun measurableSet_Ioi; intro u hu
             change exp (-1 * u) * (exp (-(u.toNNReal : ℝ)) * x.val) = _
             rw [Real.coe_toNNReal _ (le_of_lt hu), ← mul_assoc, ← exp_add]; congr 2; ring
         _ = _ := by rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num)]; norm_num; ring
  convert hY using 1
  funext t x
  change exp (-2 * (t : ℝ)) * (x : ℝ) / 2 = exp (-1 * t) * (∫ u in Ioi (0 : ℝ), H u) (flow t x)
  rw [hR]; change _ = exp (-1 * t) * (exp (-(t : ℝ)) * x.val / 2)
  rw [← mul_div_assoc, ← mul_assoc, ← exp_add]; congr 3; ring
