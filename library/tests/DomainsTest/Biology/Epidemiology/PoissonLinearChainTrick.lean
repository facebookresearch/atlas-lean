/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PoissonLinearChainTrick
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the Poisson linear chain trick

The positive-rate two-stage chain starts from two units, receives a unit inflow and feeds
an exponential downstream state starting from three units with a unit external inflow.

## Main results

* `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.kernel_first` and
  `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.kernel_transfer` check both kernel ODEs.
* `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.explicit_first` and
  `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.explicit_second` check convolutions
  and positivity.
* `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.downstream_equation` checks exponential
  downstream survival.
* `DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick.mean_field` checks the resulting
  mean-field equations.

Source: P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick':
Incorporating more flexible dwell time distributions into mean field ODE models", Journal of
Mathematical Biology 79 (2019), 1831–1883, https://doi.org/10.1007/s00285-019-01412-w;
preprint arXiv:1808.07571v1 (2018), https://doi.org/10.48550/arXiv.1808.07571, with the same
section, lemma and theorem numbering: Section 3.4, Lemma 2 and Theorem 3; Section 3.1.2,
Definition 1; Section 3.3, Corollary 1.
-/

namespace DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick

open MeasureTheory
open scoped BigOperators
open Domains.Biology.Epidemiology.PoissonLinearChain

private noncomputable def stages (j : ℕ) (t : ℝ) : ℝ :=
  if j = 1 then 1 + Real.exp (-t) else 1 + (t - 1) * Real.exp (-t)

private noncomputable def downstream (t : ℝ) : ℝ :=
  2 + Real.exp (-t) * (1 + t ^ 2 / 2 - t)

private theorem certificate (x y : ℝ → ℝ) :
    (∀ τ : ℝ, 0 ≤ τ →
      ODESolution (fun t => stageKernel (fun _ => 1) 1 t τ)
        (fun t => -(1 : ℝ) * stageKernel (fun _ => 1) 1 t τ) τ 1 ∧
      ∀ j : ℕ, 2 ≤ j →
        ODESolution (fun t => stageKernel (fun _ => 1) j t τ)
          (fun t => (1 : ℝ) * (stageKernel (fun _ => 1) (j - 1) t τ -
            stageKernel (fun _ => 1) j t τ)) τ 0) ∧
    (MeanField (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t))
        2 2 3 x y ↔
      ∃ z : ℕ → ℝ → ℝ, StageChain (fun _ => 1) (fun _ => 1) 2 2 z ∧
        (∀ t : ℝ, 0 ≤ t → x t = ∑ j ∈ Finset.Icc 1 2, z j t) ∧
        Downstream (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t)) 2 3 z y) ∧
    (∀ z : ℕ → ℝ → ℝ, StageChain (fun _ => 1) (fun _ => 1) 2 2 z →
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => (1 : ℝ) * stageKernel (fun _ => 1) j t s) volume 0 t ∧
        z j t = 2 * stageKernel (fun _ => 1) j t 0 +
          ∫ s in 0..t, (1 : ℝ) * stageKernel (fun _ => 1) j t s ∧
        0 ≤ z j t) ∧
    (∀ μ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ μ t) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable μ volume 0 T) →
      (∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → Real.exp (τ - t) = Real.exp (-intensity μ t τ)) →
      ∀ z : ℕ → ℝ → ℝ, StageChain (fun _ => 1) (fun _ => 1) 2 2 z →
        (Downstream (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t)) 2 3 z y ↔
          ODESolution y (fun t => (1 : ℝ) + (1 : ℝ) * z 2 t - μ t * y t) 0 3)) :=
  Domains.Biology.Epidemiology.PoissonLinearChainTrick.meanField_iff_stageChain
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t))
    2 2 3 x y (by norm_num) (by norm_num) (by norm_num)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; exact intervalIntegrable_const)
    (by intros; exact intervalIntegrable_const)
    (by intros; exact intervalIntegrable_const)
    (by intros; exact
      (by fun_prop : Continuous (fun τ : ℝ => Real.exp (τ - _))).aestronglyMeasurable)
    (by intro τ t _ ht; exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht)⟩)
    (by intros; simp)
    (by intro τ _ a _ b _ hab; exact Real.exp_le_exp.mpr (by linarith))

private theorem concrete_chain : StageChain (fun _ => 1) (fun _ => 1) 2 2 stages := by
  constructor
  · refine ⟨by norm_num [stages], ?_, ?_⟩
    · intro T _
      exact (by change ContDiff ℝ 1 (fun t => 1 + Real.exp (-t)); fun_prop :
        ContDiff ℝ 1 (stages 1)).contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards with t
      have h := ((hasDerivAt_id t).neg.exp).const_add 1
      convert h using 1
      · funext s
        simp [stages]
      · simp [stages]
  · intro j hj hjk
    have heq : j = 2 := by omega
    subst j
    refine ⟨by simp [stages], ?_, ?_⟩
    · intro T _
      exact (by change ContDiff ℝ 1 (fun t => 1 + (t - 1) * Real.exp (-t)); fun_prop :
        ContDiff ℝ 1 (stages 2)).contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards with t
      have h := (((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_id t).neg.exp).const_add 1
      convert h using 1
      · funext s
        simp [stages]
      · simp [stages]
        ring

private theorem downstream_ode :
    ODESolution downstream (fun t => 1 + stages 2 t - downstream t) 0 3 := by
  refine ⟨by norm_num [downstream], ?_, ?_⟩
  · intro T _
    have h : ContDiff ℝ 1 downstream := by unfold downstream; fun_prop
    exact h.contDiffOn.absolutelyContinuousOnInterval
  · filter_upwards with t
    have hp := ((((hasDerivAt_id t).pow 2).div_const 2).const_add 1).sub (hasDerivAt_id t)
    have h := (((hasDerivAt_id t).neg.exp).mul hp).const_add 2
    convert h using 1
    · rfl
    · simp [stages, downstream]
      ring

private theorem kernel_first :
    ODESolution (fun t => stageKernel (fun _ => 1) 1 t 1)
      (fun t => -stageKernel (fun _ => 1) 1 t 1) 1 1 := by
  simpa only [neg_mul, one_mul] using
    ((certificate (fun _ => 1) downstream).1 1 (by norm_num)).1

private theorem kernel_transfer :
    ODESolution (fun t => stageKernel (fun _ => 1) 2 t 1)
      (fun t => stageKernel (fun _ => 1) 1 t 1 - stageKernel (fun _ => 1) 2 t 1) 1 0 := by
  simpa only [one_mul] using
    (certificate (fun _ => 1) downstream).1 1 (by norm_num) |>.2 2 (by norm_num)

private theorem explicit_first (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => stageKernel (fun _ => 1) 1 t s) volume 0 t ∧
    1 + Real.exp (-t) = 2 * stageKernel (fun _ => 1) 1 t 0 +
      ∫ s in 0..t, stageKernel (fun _ => 1) 1 t s ∧
    0 ≤ 1 + Real.exp (-t) := by
  simpa [stages] using
    (certificate (fun _ => 1) downstream).2.2.1 stages concrete_chain 1
      (by norm_num) (by norm_num) t ht

private theorem explicit_second (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => stageKernel (fun _ => 1) 2 t s) volume 0 t ∧
    1 + (t - 1) * Real.exp (-t) = 2 * stageKernel (fun _ => 1) 2 t 0 +
      ∫ s in 0..t, stageKernel (fun _ => 1) 2 t s ∧
    0 ≤ 1 + (t - 1) * Real.exp (-t) := by
  simpa [stages] using
    (certificate (fun _ => 1) downstream).2.2.1 stages concrete_chain 2
      (by norm_num) (by norm_num) t ht

private theorem downstream_equation :
    Downstream (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t)) 2 3 stages downstream := by
  apply ((certificate (fun t => stages 1 t + stages 2 t) downstream).2.2.2
    (fun _ => 1) (by intros; norm_num) (by intros; exact intervalIntegrable_const)
    (by intro τ t _ _; simp [intensity, intervalIntegral.integral_const, neg_sub])
    stages concrete_chain).mpr
  simpa only [one_mul] using downstream_ode

private theorem mean_field :
    MeanField (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun t τ => Real.exp (τ - t))
      2 2 3 (fun t => 2 + t * Real.exp (-t)) downstream := by
  apply (certificate (fun t => 2 + t * Real.exp (-t)) downstream).2.1.mpr
  refine ⟨stages, concrete_chain, ?_, downstream_equation⟩
  intro t _
  norm_num [Finset.sum_Icc_succ_top, stages]
  ring

end DomainsTest.Biology.Epidemiology.PoissonLinearChainTrick
