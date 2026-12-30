/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Comparison
import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Backward uniqueness for the early tumour state model

Both equations use the same negative norm. The shift in the principal part absorbs
chemotaxis without the upper bound on `χ²`. The strong solution regularity already
bounds the phase, so only local coefficient estimates are needed. The prescribed
statement retains its growth, chemotaxis and initial regularity hypotheses.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted

open MeasureTheory Set L2Slices
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates Sobolev

private lemma phase_bound {n : ℕ} {d : Data n} (h : StandingAssumptions d)
    {φ₀ σ₀ : E n → ℝ} {φ μ σ : ℝ → E n → ℝ} (hs : IsStrongSolution d φ₀ σ₀ φ μ σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 d.T, ∀ᵐ x ∂volume.restrict d.Ω, |φ t x| ≤ M := by
  obtain ⟨_, _, _, hc, _⟩ := hs.1
  exact hs.2.2.1.uniform_bound h hc hs.2.1

private lemma compare_fields {n : ℕ} {d : Data n} (h : StandingAssumptions d)
    (hF : ContDiff ℝ 4 d.F) (hP : ContDiff ℝ 1 d.P) (hh : ContDiff ℝ 1 d.h)
    {a b c e : E n → ℝ} {φ μ σ ψ η ρ : ℝ → E n → ℝ}
    (hu : IsStrongSolution d a b φ μ σ) (hv : IsStrongSolution d c e ψ η ρ)
    (hφ : φ d.T =ᵐ[volume.restrict d.Ω] ψ d.T) (hσ : σ d.T =ᵐ[volume.restrict d.Ω] ρ d.T) :
    ∀ t ∈ Icc 0 d.T, φ t =ᵐ[volume.restrict d.Ω] ψ t ∧ σ t =ᵐ[volume.restrict d.Ω] ρ t := by
  obtain ⟨M₁, hm, h₁⟩ := phase_bound h hu
  obtain ⟨M₂, _, h₂⟩ := phase_bound h hv
  let M := max M₁ M₂
  have hM : 0 ≤ M := hm.trans (le_max_left _ _)
  have hf : ContDiff ℝ 3 (deriv d.F) := (contDiff_succ_iff_deriv (n := 3)).mp hF |>.2.2
  have hg : ContDiff ℝ 2 (deriv (deriv d.F)) := (contDiff_succ_iff_deriv (n := 2)).mp hf |>.2.2
  obtain ⟨_, hp⟩ := exists_control hP M
  obtain ⟨_, hh'⟩ := exists_control hh M
  obtain ⟨_, hf'⟩ := exists_control (hf.of_le (by decide)) M
  obtain ⟨_, hg'⟩ := exists_control (hg.of_le (by decide)) M
  obtain ⟨p, hpr, hpe⟩ := regular_path h hp hh' hf' hu fun t ht =>
    (h₁ t ht).mono fun _ hx => hx.trans (le_max_left _ _)
  obtain ⟨q, hqr, hqe⟩ := regular_path h hp hh' hf' hv fun t ht =>
    (h₂ t ht).mono fun _ hx => hx.trans (le_max_right _ _)
  obtain ⟨_, _, _, hφc, hσc, _⟩ := hu.1
  obtain ⟨_, _, _, hψc, hρc, _⟩ := hv.1
  let ν := volume.restrict d.Ω
  have eq {f g : E n → ℝ} (h₁ : MemLp f 2 ν) (h₂ : MemLp g 2 ν) :
      pack ν f = pack ν g ↔ f =ᵐ[ν] g := by
    rw [pack_eq h₁, pack_eq h₂, MemLp.toLp_eq_toLp_iff]
  have ht := right_mem_Icc.mpr h.T_pos.le
  have hz : ContinuousOn (fun t => ((p t).Z - (q t).Z).fst) (Icc 0 d.T) := by
    apply (hφc.continuousOn_pack.fun_sub hψc.continuousOn_pack).congr
    intro t _
    simp only [WithLp.sub_fst, (hpe t).1, (hqe t).1]
  have hs : ContinuousOn (fun t => ((p t).S - (q t).S).fst) (Icc 0 d.T) := by
    apply (hσc.continuousOn_pack.fun_sub hρc.continuousOn_pack).congr
    intro t _
    simp only [WithLp.sub_fst, (hpe t).2, (hqe t).2]
  have htz := (eq (hφc _ ht).1 (hψc _ ht).1).mpr hφ
  have hts := (eq (hσc _ ht).1 (hρc _ ht).1).mpr hσ
  have he := compare_paths h hM hp hh' hf' hg' hpr hqr hz hs
    ((hpe _).1.trans (htz.trans (hqe _).1.symm)) ((hpe _).2.trans (hts.trans (hqe _).2.symm))
  intro t ht'
  obtain ⟨h1, h2⟩ := he t ht'
  rw [(hpe t).1, (hqe t).1] at h1
  rw [(hpe t).2, (hqe t).2] at h2
  exact ⟨(eq (hφc _ ht').1 (hψc _ ht').1).mp h1, (eq (hσc _ ht').1 (hρc _ ht').1).mp h2⟩

/-- **Backward uniqueness for strong solutions of the tumour model.** Assume the standing
hypotheses A1–A6 (`StandingAssumptions d`), `F ∈ C⁴(ℝ)`, `P, h ∈ C¹(ℝ)`, the growth bound
`GrowthA5 P q` for some `q ∈ [1, 2]`, and `χ² < 2`. Let `φ₀¹, φ₀²` lie in the Neumann space `W`
(with gradients `Dφ₀¹, Dφ₀²` and Laplacians `Lφ₀¹, Lφ₀²`), let `σ₀¹, σ₀² ∈ H¹(Ω)` (with
gradients `Dσ₀¹, Dσ₀²`), and let `(φᵢ, μᵢ, σᵢ)` be a strong solution with initial data
`(φ₀ⁱ, σ₀ⁱ)` for `i = 1, 2`. If `φ₁ T = φ₂ T` and `σ₁ T = σ₂ T` a.e. in `Ω`, then
`φ₁ t = φ₂ t` and `σ₁ t = σ₂ t` a.e. in `Ω` for every `t ∈ [0, T]`, and in particular
`φ₀¹ = φ₀²` and `σ₀¹ = σ₀²` a.e. in `Ω`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 4.4 (with the
strong solutions of Theorem 4.1). -/
public theorem backward_uniqueness {n : ℕ} (d : Data n) (hA : StandingAssumptions d)
    (hF : ContDiff ℝ 4 d.F) (hP : ContDiff ℝ 1 d.P) (hh : ContDiff ℝ 1 d.h)
    (hq : ∃ q ∈ Icc (1 : ℝ) 2, GrowthA5 d.P q) (hχ : d.χ ^ 2 < 2)
    {φ₀₁ σ₀₁ φ₀₂ σ₀₂ Lφ₀₁ Lφ₀₂ : E n → ℝ} {Dφ₀₁ Dφ₀₂ Dσ₀₁ Dσ₀₂ : Fin n → E n → ℝ}
    (hφ₀₁ : MemNeumannH2 d.Ω φ₀₁ Dφ₀₁ Lφ₀₁) (hσ₀₁ : IsWeakGradient d.Ω σ₀₁ Dσ₀₁)
    (hφ₀₂ : MemNeumannH2 d.Ω φ₀₂ Dφ₀₂ Lφ₀₂) (hσ₀₂ : IsWeakGradient d.Ω σ₀₂ Dσ₀₂)
    {φ₁ μ₁ σ₁ φ₂ μ₂ σ₂ : ℝ → E n → ℝ}
    (h₁ : IsStrongSolution d φ₀₁ σ₀₁ φ₁ μ₁ σ₁) (h₂ : IsStrongSolution d φ₀₂ σ₀₂ φ₂ μ₂ σ₂)
    (hTφ : φ₁ d.T =ᵐ[volume.restrict d.Ω] φ₂ d.T)
    (hTσ : σ₁ d.T =ᵐ[volume.restrict d.Ω] σ₂ d.T) :
    (∀ t ∈ Icc 0 d.T, φ₁ t =ᵐ[volume.restrict d.Ω] φ₂ t ∧ σ₁ t =ᵐ[volume.restrict d.Ω] σ₂ t) ∧
      φ₀₁ =ᵐ[volume.restrict d.Ω] φ₀₂ ∧ σ₀₁ =ᵐ[volume.restrict d.Ω] σ₀₂ := by
  -- The comparison only uses the standing assumptions and the extra smoothness above.
  have he := compare_fields hA hF hP hh h₁ h₂ hTφ hTσ
  obtain ⟨hφ, hσ⟩ := he 0 (left_mem_Icc.mpr hA.T_pos.le)
  obtain ⟨_, _, _, _, _, hφ₁, hσ₁, _⟩ := h₁.1
  obtain ⟨_, _, _, _, _, hφ₂, hσ₂, _⟩ := h₂.1
  exact ⟨he, hφ₁.symm.trans (hφ.trans hφ₂), hσ₁.symm.trans (hσ.trans hσ₂)⟩

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted
