/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Reaction

open MeasureTheory L2Slices Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {Ω : Set (E n)} {u v c : E n → ℝ} {F : ℝ → ℝ} {M A : ℝ}
    (hf : Control F M A) (hc : ∀ᵐ x ∂volume.restrict Ω, |c x| ≤ 0)
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω))
    (hu' : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ M) (hv' : ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ M)
    (h₁ : MemLp (fun x => c x * F (u x)) 2 (volume.restrict Ω))
    (h₂ : MemLp (fun x => c x * F (v x)) 2 (volume.restrict Ω)) :
    pack (volume.restrict Ω) (fun x => c x * F (u x)) =
      pack (volume.restrict Ω) (fun x => c x * F (v x)) := by
  simpa [sub_eq_zero] using treatment_le hf le_rfl hc hu hv hu' hv' h₁ h₂
