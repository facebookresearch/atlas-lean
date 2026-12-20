/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn

/-!
# Simultaneous convergence on every finite time interval
-/

open WantedExt.Biology.CancerGenomics.StochasticImmunotherapyWanted
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics

example {G P Z W : Type*} [Fintype G] [Fintype P]
    [Fintype Z] [Fintype W] [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (M : Params G P Z W) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y : Event G P Z W → ℝ≥0 → Ω → ℕ}
    {X : ℕ → Ω → ℝ → Trait G P Z W → ℕ} {v₀ : Trait G P Z W → ℝ} {x : ℝ → Trait G P Z W → ℝ}
    (hY : ∀ r, IsPoissonProcess (Y r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath (M.chain K) (fun r u => Y r u ω) (X K ω))
    (hinit : ∀ᵐ ω ∂Pr, Tendsto (fun K => StochasticCRNLLN.scaled K (X K ω 0)) atTop (𝓝 v₀))
    (hx : M.IsSolution x) (hx0 : x 0 = v₀) :
    ∀ᵐ ω ∂Pr, ∀ T : ℝ, TendstoUniformlyOn
      (fun K t => StochasticCRNLLN.scaled K (X K ω t)) x atTop (Icc 0 T) := by
  have hall := ae_all_iff.2 fun n : ℕ =>
    ae_tendstoUniformlyOn M hY hchain hinit hx hx0 (T := (n : ℝ) + 1) (by positivity)
  filter_upwards [hall] with ω hω T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  exact (hω n).mono (Icc_subset_Icc_right (hn.le.trans (le_add_of_nonneg_right one_pos.le)))
