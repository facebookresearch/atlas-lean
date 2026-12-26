/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted

-- The representatives at time zero need not coincide pointwise with the initial data.
example {n : ℕ} (d : Data n) (hA : StandingAssumptions d)
    (hF : ContDiff ℝ 4 d.F) (hP : ContDiff ℝ 1 d.P) (hh : ContDiff ℝ 1 d.h)
    (hq : ∃ q ∈ Icc (1 : ℝ) 2, GrowthA5 d.P q) (hχ : d.χ ^ 2 < 2)
    {a b c e La Lc : E n → ℝ} {Da Db Dc De : Fin n → E n → ℝ}
    (ha : MemNeumannH2 d.Ω a Da La) (hb : IsWeakGradient d.Ω b Db)
    (hc : MemNeumannH2 d.Ω c Dc Lc) (he : IsWeakGradient d.Ω e De)
    {φ μ σ ψ η ρ : ℝ → E n → ℝ}
    (hu : IsStrongSolution d a b φ μ σ) (hv : IsStrongSolution d c e ψ η ρ)
    (hφ : φ d.T =ᵐ[volume.restrict d.Ω] ψ d.T) (hσ : σ d.T =ᵐ[volume.restrict d.Ω] ρ d.T) :
    φ 0 =ᵐ[volume.restrict d.Ω] ψ 0 ∧ b =ᵐ[volume.restrict d.Ω] e := by
  have h := backward_uniqueness d hA hF hP hh hq hχ ha hb hc he hu hv hφ hσ
  exact ⟨(h.1 0 (left_mem_Icc.mpr hA.T_pos.le)).1, h.2.2⟩
