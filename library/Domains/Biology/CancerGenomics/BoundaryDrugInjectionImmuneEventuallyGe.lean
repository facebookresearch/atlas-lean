/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Domains.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay

/-!
# Eventual lower bound of the immune density

Let `X` be a global weak solution of the chemotherapy model of
`Domains.Biology.CancerGenomics.BoundaryDrugInjection` whose densities are bounded uniformly in
time. If the immune source is at least `β > 0` and the initial immune density is at least `ι > 0`
almost everywhere, then for some `γ > 0` the immune density is at least `γ` almost everywhere in
`Ω` at all large times (`immune_eventually_ge`). The proof applies the comparison principle
`weak_comparison` to `e^{K t} (γ - I)`, where the immune reaction term is at least `β - K I`.

The statement is the bound (12) in the proof of Theorem 2.7 of J. Morgan, B. Q. Tang, H.-M. Yin,
"Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer
Treatment", arXiv:2408.02227v2 (2024) (not read; unverified).
-/

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (cylMeasure)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

-- `hvan` belongs to the statement; the proof does not use it.
set_option linter.unusedVariables false in
/-- **Eventual positive lower bound of the immune cells** (Morgan, Tang and Yin, the bound (12)
in the proof of Theorem 2.7). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
injection rate `v` and the immune source `s` satisfy the input bound (H2) on every `(0, τ)`,
`τ > 0`, with one constant `A₁`, let `‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let
`s ≥ β` almost everywhere in `(0, τ) × Ω` for every `τ`, with `β > 0`, and let `I₀ ≥ ι`
almost everywhere in `Ω` for some `ι > 0`. Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`). Then there are `γ > 0` and a time `t₁` such that `I(t) ≥ γ` almost
everywhere in `Ω` for every `t ≥ t₁`: `liminf_{t → ∞} inf_Ω I(t) > 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5),
Theorem 2.7 and (12). -/
public theorem immune_eventually_ge {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ A₁ C β : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (v : ℝ → E n → ℝ)
    (hv : ∀ τ : ℝ, 0 < τ → M.InputBound v τ A₁) (hvan : M.InputVanishes v) (hβ : 0 < β)
    (hs : ∀ τ : ℝ, ∀ᵐ z ∂cylMeasure τ M.Ω, β ≤ M.s z.1 z.2)
    (hI₀ : ∃ ι : ℝ, 0 < ι ∧ ∀ᵐ x ∂volume.restrict M.Ω, ι ≤ M.init 2 x) (X : State n)
    (hX : M.IsGlobalWeakSolution v X) (hC : X.BoundedBy M.Ω C) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → ∀ᵐ x ∂volume.restrict M.Ω, γ ≤ X.I t x := by
  obtain ⟨ι, hι, hI₀⟩ := hI₀
  have hP := hM.rates_pos
  have hb := hP.b₃_pos
  have hc := hP.c₁_pos
  have hR : 0 < R₀ := by
    obtain ⟨x, hx⟩ := hM.domain.isConnected.nonempty
    have h := hM.r_bounds.2 2 0 le_rfl x hx 0 le_rfl
    exact hM.r_bounds.1.trans_le (h.1.trans h.2)
  let D := max C 0
  let K := R₀ * M.rates.b₃ * D + M.rates.c₁ * D + M.rates.k₁ + M.rates.a₁
  have hK : 0 < K := by
    have := hP.k₁_pos
    have := hP.a₁_pos
    have : 0 ≤ D := le_max_right _ _
    positivity
  let γ := min ι (β / K)
  refine ⟨γ, lt_min hι (div_pos hβ hK), 1, fun t ht => ?_⟩
  have ht₀ : 0 < t := one_pos.trans_le ht
  have hτ : 0 < t + 1 := by linarith
  have hXt := hX (t + 1) hτ
  have hI := hXt.2.2.2.2.2.1
  obtain ⟨-, hm⟩ := ae_densities_mem hM hXt hC
  -- The reaction term is the sum of its value without source and the source.
  have hF : MemLp (Function.uncurry fun t x => M.reaction t x (X.densities t x) 2) 2
      (cylMeasure (t + 1) M.Ω) := by
    let q (y : ℝ × (Fin 4 → ℝ)) := immuneRate M.rates y.1 0 (y.2 1) (y.2 2) (y.2 3)
    have hq : Measurable q := by
      unfold q immuneRate
      fun_prop
    have hqc : ContinuousOn q (Icc 0 R₀ ×ˢ Icc 0 fun _ => C) := by
      have : ∀ y ∈ Icc 0 R₀ ×ˢ Icc (0 : Fin 4 → ℝ) fun _ => C, M.rates.α + y.2 1 ≠ 0 :=
        fun y hy => (add_pos_of_pos_of_nonneg hP.α_pos (hy.2.1 1)).ne'
      unfold q immuneRate
      fun_prop (disch := assumption)
    have := isFiniteMeasure_cylMeasure hM.domain (t + 1)
    have hs' : MemLp (Function.uncurry M.s) ⊤ (cylMeasure (t + 1) M.Ω) :=
      (le_add_self.trans (hv _ hτ).2.2.2.2).trans_lt ENNReal.ofReal_lt_top
    refine ((memLp_reaction hM hXt hC 2 hq hqc).add (hs'.mono_exponent le_top)).ae_eq
      (ae_of_all _ fun z => ?_)
    change immuneRate _ _ 0 _ _ _ + M.s z.1 z.2 = immuneRate _ _ (M.s z.1 z.2) _ _ _
    unfold immuneRate
    ring
  have ha : ∀ᵐ z ∂cylMeasure (t + 1) M.Ω, 0 ≤ M.d 2 z.1 z.2 (X.I z.1 z.2) := by
    filter_upwards [hm] with z hz
    exact hM.d_ge.1.le.trans (hM.d_ge.2 2 z.1 hz.1.1.1.le z.2 hz.1.2 _ (hz.2.1 2))
  have he : ContDiff ℝ ∞ fun r => Real.exp (K * r) := (contDiff_const.mul contDiff_id).exp
  have hd (r : ℝ) : HasDerivAt (fun r => Real.exp (K * r)) (Real.exp (K * r) * K) r := by
    simpa using ((hasDerivAt_id r).const_mul K).exp
  have hle := weak_comparison hM.domain hI
    (fun i => memLp_diffusivity_mul hM hXt hC 2 (hI.1.2.1 i)) hF ha
    (α := fun r => -Real.exp (K * r)) (β := fun r => γ * Real.exp (K * r)) he.neg
    (contDiff_const.mul he) le_rfl ht₀ (lt_add_one t) ?_ ?_
  · filter_upwards [hle] with x hx
    exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos (K * t))
  · filter_upwards [hm, hs (t + 1)] with z hz hsz _
    have hD j : X.densities z.1 z.2 j ≤ D := (hz.2.2 j).trans (le_max_left _ _)
    have hr := hM.r_bounds.2 2 z.1 hz.1.1.1.le z.2 hz.1.2 _ hz.2.1
    have h₂ := hz.2.1 2
    have hKI : β - K * X.I z.1 z.2 ≤ M.reaction z.1 z.2 (X.densities z.1 z.2) 2 := by
      refine (sub_le_sub hsz (mul_le_mul_of_nonneg_right ?_ h₂)).trans (le_immuneRate M.rates
        (hM.r_bounds.1.le.trans hr.1) hP.ρ_pos.le hP.a₁_pos.le hP.α_pos (hz.2.1 1) h₂)
      unfold K
      gcongr
      exacts [hr.2, hD 2, hD 1]
    have hγ : γ * K ≤ β := (le_div_iff₀ hK).1 (min_le_right _ _)
    rw [(hd z.1).fun_neg.deriv, ((hd z.1).const_mul γ).deriv]
    linarith [mul_le_mul_of_nonneg_left ((sub_le_sub_right hγ _).trans hKI)
      (Real.exp_pos (K * z.1)).le]
  · filter_upwards [hI.2.2.1, hI₀] with x hx hx'
    have h₀ : γ ≤ X.I 0 x := (min_le_left _ _).trans (hx ▸ hx')
    simpa using h₀

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
