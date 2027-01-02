/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThresholdDelayEpidemic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Local stability of the equilibria of a threshold-delay COVID-19 model

The model of Qesmi and Hammoumi (2021) has a state-dependent delay, so its local stability is
proved here directly, without a semiflow on a space of histories.

## Main results

* `WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.equilibrium_stability`: for
  admissible parameters, the disease-free equilibrium is locally asymptotically stable when the
  control reproduction number is below one and unstable when it is above one; every endemic
  equilibrium with negative slope factor is unstable; and if the control reproduction number is
  one and the slope factor is positive on `(0, ∞)`, then for every slightly larger transmission
  rate every endemic equilibrium is locally asymptotically stable.

## Proof outline

* A bound for the inverse of the characteristic operator on a vertical line gives, by Plancherel's
  theorem, an `L²` bound for paths that solve the linearized delay equation up to an error
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.l2_resolvent`,
  `WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.absorb`).
* When the bound holds on the closed right half plane, exponential weights lower the growth rate
  of such a path step by step until it is negative
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.descent`); this gives stability
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.linearized_stability`).
* When the linearization has a positive real root, a solution starting along the corresponding
  exponential cannot remain inside a sufficiently small ball around the equilibrium
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.linearized_instability`); such
  solutions of the model exist by Picard iteration for a truncated field
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.exists_model_solution`).
* An elementary inequality excludes characteristic roots in the closed right half plane
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.reduced_ne`), and the
  intermediate value theorem gives a positive real root in the unstable cases
  (`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.exists_real_root`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", in *Analysis of Infectious Disease Problems
(Covid-19) and Their Global Impact*, Infosys Science Foundation Series, Springer, Singapore (2021),
159–190 (not read; unverified); preprint arXiv:2012.05998v1, Section 1.7.2 (not read; unverified).
Statement numbers here are the preprint's.
-/

namespace WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted

open MeasureTheory Filter Topology Set
open scoped FourierTransform
open Domains.Biology.Epidemiology.ThresholdDelayEpidemic
open MathlibExt.Dynamics.DelayEquilibriumStability

section

private theorem integral_right_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G G' : ℝ → E} (hc : Continuous G)
    (hd : ∀ t, HasDerivWithinAt G (G' t) (Ici t) t) (hG : Integrable G) (hG' : Integrable G') :
    ∫ t, G' t = 0 ∧ ∀ t, ∫ s in Iic t, G' s = G t := by
  have hftc : ∀ a b, ∫ s in a..b, G' s = G b - G a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hc.continuousOn
      (fun x _ => (hd x).mono Ioi_subset_Ici_self) hG'.intervalIntegrable
  have h1 : Tendsto (fun a => G 0 - ∫ s in a..0, G' s) atBot (𝓝 (G 0 - ∫ s in Iic 0, G' s)) :=
    tendsto_const_nhds.sub
      (intervalIntegral_tendsto_integral_Iic 0 hG'.integrableOn tendsto_id)
  have h2 : Tendsto (fun b => G 0 + ∫ s in 0..b, G' s) atTop (𝓝 (G 0 + ∫ s in Ioi 0, G' s)) :=
    tendsto_const_nhds.add
      (intervalIntegral_tendsto_integral_Ioi 0 hG'.integrableOn tendsto_id)
  have hbot : G 0 - ∫ s in Iic 0, G' s = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto (hG.integrableAtFilter atBot) (fun s hs => ?_)
      (h1.congr fun a => ?_)
    · obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
      exact measure_mono_top (show Iic a ⊆ s from fun x hx => ha x hx) Real.volume_Iic
    · rw [hftc]; abel
  have htop : G 0 + ∫ s in Ioi 0, G' s = 0 := by
    refine IntegrableAtFilter.eq_zero_of_tendsto (hG.integrableAtFilter atTop) (fun s hs => ?_)
      (h2.congr fun a => ?_)
    · obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
      exact measure_mono_top (show Ici a ⊆ s from fun x hx => ha x hx) Real.volume_Ici
    · rw [hftc]; abel
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hG'.integrableOn
    hG'.integrableOn
  refine ⟨?_, fun t => ?_⟩
  · rw [← hsplit, sub_eq_zero.1 hbot |>.symm, add_comm, add_comm, htop]
  · have := intervalIntegral.integral_Iic_sub_Iic (a := (0 : ℝ)) (b := t) hG'.integrableOn
      hG'.integrableOn
    rw [hftc, ← sub_eq_zero.1 hbot] at this
    exact sub_left_injective this

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem norm_sq_toL2 (F : Lp V 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) F F
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ t, ‖F t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    exact h
  exact_mod_cast h'

-- Hilbert-space-valued version of the comparison of the two Fourier transforms by smooth test
-- functions; its scalar case is private in
-- `MathlibExt.Analysis.Fourier.AiryKatoSmoothingIdentity`.
private theorem plancherel_of_integrable {f : ℝ → V} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁
  have hae : 𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp V 2 (volume : Measure ℝ)) := by
    refine ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      ((Lp.memLp _).locallyIntegrable (by norm_num)) fun g hg hgc => ?_
    have hφc : HasCompactSupport fun t => (g t : ℂ) :=
      hgc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
    set φ : SchwartzMap ℝ ℂ := hφc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg) with hφ
    have hφg : ∀ t, φ t = (g t : ℂ) := fun t => rfl
    have hL : ∫ t, g t • 𝓕 f t = ∫ t, 𝓕 φ t • f t := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
        (ν := volume) Real.continuous_fourierChar continuous_inner φ.integrable h₁
      calc ∫ t, g t • 𝓕 f t = ∫ t, φ t • 𝓕 f t := by simp [hφg]
        _ = _ := by rw [SchwartzMap.fourier_coe]; simpa using! h.symm
    have hR : ∫ t, g t • (𝓕 (h₂.toLp f) : Lp V 2 (volume : Measure ℝ)) t =
        ∫ t, 𝓕 φ t • f t := by
      have h := congrArg (fun T : TemperedDistribution ℝ V => T φ)
        (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
      calc _ = ∫ t, φ t • (𝓕 (h₂.toLp f) : Lp V 2 (volume : Measure ℝ)) t := by simp [hφg]
        _ = _ := h.symm
        _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [h₂.coeFn_toLp] with t ht
          rw [ht]
    rw [hL, hR]
  refine ⟨(memLp_congr_ae hae).2 (Lp.memLp _), ?_⟩
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ‖(𝓕 (h₂.toLp f) : Lp V 2 (volume : Measure ℝ))‖ ^ 2 := by
        rw [norm_sq_toL2]
        refine integral_congr_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [hξ]
    _ = ∫ t, ‖f t‖ ^ 2 := by
        rw [Lp.norm_fourier_eq, norm_sq_toL2]
        refine integral_congr_ae ?_
        filter_upwards [h₂.coeFn_toLp] with t ht
        rw [ht]

/-- The characteristic operator `v ↦ z v - A₀ v - e^{-zτ} A₁ v` of the linear delay equation
`y'(t) = A₀ y(t) + A₁ y(t - τ)` at the frequency `z`. -/
private noncomputable def charOp (A₀ A₁ : V →L[ℂ] V) (τ : ℝ) (z : ℂ) (v : V) : V :=
  z • v - A₀ v - Complex.exp (-(z * τ)) • A₁ v

private theorem l2_resolvent {A₀ A₁ : V →L[ℂ] V} {γ τ C : ℝ}
    (hres : ∀ ω : ℝ, ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ (γ + ω * Complex.I) v‖)
    {u f : ℝ → V} (hc : Continuous u)
    (hd : ∀ t, HasDerivWithinAt u (-((γ : ℂ) • u t) + A₀ (u t) +
      Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) + f t) (Ici t) t)
    (hu1 : Integrable u) (hu2 : MemLp u 2) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ t, ‖u t‖ ^ 2 ≤ C ^ 2 * ∫ t, ‖f t‖ ^ 2 := by
  obtain ⟨hUm, hU⟩ := plancherel_of_integrable hu1 hu2
  obtain ⟨hFm, hF⟩ := plancherel_of_integrable hf1 hf2
  have key : ∀ ξ : ℝ, charOp A₀ A₁ τ (γ + (2 * Real.pi * ξ : ℝ) * Complex.I) (𝓕 u ξ) = 𝓕 f ξ := by
    intro ξ
    set z : ℂ := (2 * Real.pi * ξ : ℝ) * Complex.I with hz
    set e : ℝ → ℂ := fun t => Complex.exp (-(z * t)) with he
    have hfour : ∀ g : ℝ → V, 𝓕 g ξ = ∫ t, e t • g t := by
      intro g
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [he, hz]
      congr 2
      push_cast
      ring
    have hec : Continuous e := by fun_prop
    have hen : ∀ t, ‖e t‖ = 1 := by
      intro t
      simp only [he, hz, Complex.norm_exp]
      simp
    have hint : ∀ g : ℝ → V, Integrable g → Integrable fun t => e t • g t := by
      intro g hg
      refine hg.norm.mono' (hec.aestronglyMeasurable.smul hg.1) (Eventually.of_forall fun t => ?_)
      rw [norm_smul, hen, one_mul]
    have hud : Integrable fun t => u (t - τ) := hu1.comp_sub_right τ
    have hed : ∀ t, HasDerivWithinAt e (-z * e t) (Ici t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -(z * (s : ℂ))) (-z) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul z).neg.comp_ofReal
      have := h1.cexp
      simp only [he]
      rw [mul_comm]
      exact this.hasDerivWithinAt
    have hG := integral_right_deriv (G := fun t => e t • u t) (hec.smul hc)
      (fun t => (hed t).smul (hd t)) (hint u hu1) ?_
    · have hzero := hG.1
      have hsplit : ∀ t, e t • (-((γ : ℂ) • u t) + A₀ (u t) +
          Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) + f t) + (-z * e t) • u t =
          -(((γ : ℂ) + z) • (e t • u t)) + A₀ (e t • u t) +
            Complex.exp (-(γ * τ)) • A₁ (e t • u (t - τ)) + e t • f t := by
        intro t
        simp only [map_smul, smul_add, add_smul, add_mul, smul_neg, smul_smul, neg_mul, neg_smul]
        rw [mul_comm (e t) (γ : ℂ), mul_comm (e t) (Complex.exp _)]
        abel
      simp_rw [hsplit] at hzero
      have i1 : Integrable fun t => -(((γ : ℂ) + z) • (e t • u t)) :=
        ((hint u hu1).smul ((γ : ℂ) + z)).neg
      have i2 : Integrable fun t => A₀ (e t • u t) := A₀.integrable_comp (hint u hu1)
      have i3 : Integrable fun t => Complex.exp (-(γ * τ)) • A₁ (e t • u (t - τ)) :=
        (A₁.integrable_comp (hint _ hud)).smul _
      have i12 : Integrable fun t => -(((γ : ℂ) + z) • (e t • u t)) + A₀ (e t • u t) := i1.add i2
      have i123 : Integrable fun t => -(((γ : ℂ) + z) • (e t • u t)) + A₀ (e t • u t) +
          Complex.exp (-(γ * τ)) • A₁ (e t • u (t - τ)) := i12.add i3
      rw [integral_add i123 (hint f hf1), integral_add i12 i3,
        integral_add i1 i2, integral_neg, integral_smul, integral_smul,
        A₀.integral_comp_comm (hint u hu1), A₁.integral_comp_comm (hint _ hud)] at hzero
      have hshift : ∫ t, e t • u (t - τ) = Complex.exp (-(z * τ)) • ∫ t, e t • u t := by
        rw [← integral_smul, ← integral_sub_right_eq_self
          (fun t => Complex.exp (-(z * τ)) • e t • u t) τ]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [he, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hshift, ← hfour, ← hfour, map_smul, smul_smul, ← Complex.exp_add] at hzero
      unfold charOp
      have hexp : -((γ : ℂ) * τ) + -(z * τ) = -(((γ : ℂ) + z) * τ) := by ring
      rw [hexp] at hzero
      rw [← sub_eq_zero, ← neg_eq_zero, ← hzero]
      abel
    · have : Integrable fun t => -((γ : ℂ) • u t) + A₀ (u t) +
          Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) + f t :=
        (((hu1.smul (γ : ℂ)).neg.add (A₀.integrable_comp hu1)).add
          ((A₁.integrable_comp hud).smul _)).add hf1
      refine (hint _ this).add ?_
      simp_rw [mul_smul]
      exact (hint u hu1).smul (-z)
  rw [← hU, ← hF, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
    ((hFm.integrable_norm_pow (by norm_num)).const_mul _) (Eventually.of_forall fun ξ => ?_)
  have h := hres (2 * Real.pi * ξ) (𝓕 u ξ)
  rw [key] at h
  calc ‖𝓕 u ξ‖ ^ 2 ≤ (C * ‖𝓕 f ξ‖) ^ 2 := by gcongr
    _ = C ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by ring

omit [CompleteSpace V] in
private theorem norm_sq_le_integral {u u' : ℝ → V} (hc : Continuous u)
    (hd : ∀ t, HasDerivWithinAt u (u' t) (Ici t) t) (hu : MemLp u 2) (hu' : MemLp u' 2) (t : ℝ) :
    ‖u t‖ ^ 2 ≤ (∫ s, ‖u s‖ ^ 2) + ∫ s, ‖u' s‖ ^ 2 := by
  let instLocalAuto1 : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have h1 : Integrable fun s => ‖u s‖ ^ 2 := hu.integrable_norm_pow (by norm_num)
  have h2 : Integrable fun s => ‖u' s‖ ^ 2 := hu'.integrable_norm_pow (by norm_num)
  have hb : ∀ s, |2 * inner ℝ (u s) (u' s)| ≤ ‖u s‖ ^ 2 + ‖u' s‖ ^ 2 := by
    intro s
    rw [abs_mul, abs_two]
    nlinarith [abs_real_inner_le_norm (u s) (u' s), sq_nonneg (‖u s‖ - ‖u' s‖)]
  have hint : Integrable fun s => 2 * inner ℝ (u s) (u' s) :=
    (h1.add h2).mono' ((hu.aestronglyMeasurable.inner hu'.aestronglyMeasurable).const_mul 2)
      (Eventually.of_forall hb)
  have h := (integral_right_deriv (G := fun s => ‖u s‖ ^ 2) (hc.norm.pow 2)
    (fun s => (hd s).norm_sq) h1 hint).2 t
  rw [← h, ← integral_add h1 h2]
  calc ∫ s in Iic t, 2 * inner ℝ (u s) (u' s) ≤ ∫ s in Iic t, (‖u s‖ ^ 2 + ‖u' s‖ ^ 2) :=
        setIntegral_mono hint.integrableOn (h1.add h2).integrableOn
          fun s => (le_abs_self _).trans (hb s)
    _ ≤ ∫ s, (‖u s‖ ^ 2 + ‖u' s‖ ^ 2) :=
        setIntegral_le_integral (h1.add h2) (Eventually.of_forall fun s => by positivity)

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem integral_three {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) (a b c : ℝ) :
    ∫ s, (a * f s + (b * g s + c * h s)) =
      a * (∫ s, f s) + (b * (∫ s, g s) + c * ∫ s, h s) := by
  have h1 : Integrable fun s => b * g s + c * h s := (hg.const_mul b).add (hh.const_mul c)
  rw [integral_add (hf.const_mul a) h1, integral_add (hg.const_mul b) (hh.const_mul c),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The constant in the pointwise bound of `absorb`, from the resolvent bound `C`, the size `a` of
the linearization, the size `κ` of the error and the abscissa `γ` of the vertical line. -/
private def growthK (C a κ γ : ℝ) : ℝ := 6 * C ^ 2 * (1 + 6 * (γ + a) ^ 2 + 18 * κ ^ 2) + 9

/-- Absorption: if the characteristic operator is bounded below on the line `Re z = γ` and `κ` is
small for that bound, then an integrable and square-integrable path that solves the linear equation
with abscissa `γ` up to `g(t) + κ (‖u(t)‖ + ‖u(t - τ)‖)` is bounded by the `L²` norm of `g`. -/
private theorem absorb {A₀ A₁ : V →L[ℂ] V} {γ τ C κ : ℝ} (hγ : 0 ≤ γ)
    (hres : ∀ ω : ℝ, ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ (γ + ω * Complex.I) v‖)
    (hκ : 12 * C ^ 2 * κ ^ 2 ≤ 1) {u u' : ℝ → V} {g : ℝ → ℝ} (hc : Continuous u)
    (hd : ∀ t, HasDerivWithinAt u (u' t) (Ici t) t) (hu1 : Integrable u) (hu2 : MemLp u 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hb : ∀ t, ‖u' t + (γ : ℂ) • u t - A₀ (u t) - Complex.exp (-(γ * τ)) • A₁ (u (t - τ))‖ ≤
      g t + κ * (‖u t‖ + ‖u (t - τ)‖)) (hτ : 0 ≤ τ) (t : ℝ) :
    ‖u t‖ ^ 2 ≤ growthK C (‖A₀‖ + ‖A₁‖) κ γ * ∫ s, g s ^ 2 := by
  set f : ℝ → V := fun t =>
    u' t + (γ : ℂ) • u t - A₀ (u t) - Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) with hf
  set U := ∫ s, ‖u s‖ ^ 2 with hU
  set J := ∫ s, g s ^ 2 with hJ
  have hud1 : Integrable fun t => u (t - τ) := hu1.comp_sub_right τ
  have hud2 : MemLp (fun t => u (t - τ)) 2 :=
    hu2.comp_measurePreserving (measurePreserving_sub_right volume τ)
  have hu'm : AEStronglyMeasurable u' volume := by
    refine (aestronglyMeasurable_derivWithin_Ici u volume).congr (Eventually.of_forall fun t => ?_)
    exact (hd t).derivWithin (uniqueDiffWithinAt_Ici t)
  have hfm : AEStronglyMeasurable f volume :=
    ((hu'm.add (hu1.1.const_smul (γ : ℂ))).sub (A₀.continuous.comp_aestronglyMeasurable hu1.1)).sub
      ((A₁.continuous.comp_aestronglyMeasurable hud1.1).const_smul _)
  have hG1 : Integrable fun t => g t + κ * (‖u t‖ + ‖u (t - τ)‖) :=
    hg1.add ((hu1.norm.add hud1.norm).const_mul κ)
  have hG2 : MemLp (fun t => g t + κ * (‖u t‖ + ‖u (t - τ)‖)) 2 :=
    hg2.add ((hu2.norm.add hud2.norm).const_mul κ)
  have hf1 : Integrable f := hG1.mono' hfm (Eventually.of_forall hb)
  have hf2 : MemLp f 2 := hG2.mono' hfm (Eventually.of_forall hb)
  have hmain := l2_resolvent (f := f) hres hc (fun t => by
    convert hd t using 1
    simp only [hf]
    abel) hu1 hu2 hf1 hf2
  have su : Integrable fun s => ‖u s‖ ^ 2 := hu2.integrable_norm_pow (by norm_num)
  have sud : Integrable fun s => ‖u (s - τ)‖ ^ 2 := hud2.integrable_norm_pow (by norm_num)
  have sg : Integrable fun s => g s ^ 2 := by
    simpa using hg2.integrable_norm_pow (by norm_num)
  have sf : Integrable fun s => ‖f s‖ ^ 2 := hf2.integrable_norm_pow (by norm_num)
  have hUd : ∫ s, ‖u (s - τ)‖ ^ 2 = U := integral_sub_right_eq_self (fun s => ‖u s‖ ^ 2) τ
  have hU0 : 0 ≤ U := integral_nonneg fun s => by positivity
  have hJ0 : 0 ≤ J := integral_nonneg fun s => by positivity
  have hfbound : ∫ s, ‖f s‖ ^ 2 ≤ 3 * J + 6 * κ ^ 2 * U := by
    calc ∫ s, ‖f s‖ ^ 2 ≤ ∫ s, (3 * g s ^ 2 + (3 * κ ^ 2 * ‖u s‖ ^ 2 +
          3 * κ ^ 2 * ‖u (s - τ)‖ ^ 2)) := by
          refine integral_mono sf ((sg.const_mul 3).add ((su.const_mul _).add (sud.const_mul _)))
            fun s => ?_
          have h := hb s
          have h0 := norm_nonneg (f s)
          have : ‖f s‖ ^ 2 ≤ (g s + κ * (‖u s‖ + ‖u (s - τ)‖)) ^ 2 := by gcongr
          refine this.trans ?_
          nlinarith [sq_nonneg (g s - κ * ‖u s‖), sq_nonneg (g s - κ * ‖u (s - τ)‖),
            sq_nonneg (κ * ‖u s‖ - κ * ‖u (s - τ)‖)]
      _ = 3 * J + (3 * κ ^ 2 * U + 3 * κ ^ 2 * U) := by
          rw [integral_three sg su sud, hUd]
      _ = _ := by ring
  have hUbound : U ≤ 6 * C ^ 2 * J := by
    have h1 : U ≤ C ^ 2 * (3 * J + 6 * κ ^ 2 * U) :=
      hmain.trans (mul_le_mul_of_nonneg_left hfbound (sq_nonneg C))
    nlinarith [mul_le_mul_of_nonneg_right hκ hU0]
  set a := ‖A₀‖ + ‖A₁‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hu'b : ∀ s, ‖u' s‖ ^ 2 ≤
      3 * (γ + a) ^ 2 * ‖u s‖ ^ 2 + (3 * (γ + a) ^ 2 * ‖u (s - τ)‖ ^ 2 + 3 * ‖f s‖ ^ 2) := by
    intro s
    have he : ‖Complex.exp (-((γ : ℂ) * τ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ γ * τ := mul_nonneg hγ hτ
      simpa using this
    have h1 : u' s = -((γ : ℂ) • u s) + A₀ (u s) + Complex.exp (-(γ * τ)) • A₁ (u (s - τ)) +
        f s := by simp only [hf]; abel
    have h2 : ‖u' s‖ ≤ (γ + a) * ‖u s‖ + (γ + a) * ‖u (s - τ)‖ + ‖f s‖ := by
      rw [h1]
      have e1 : ‖(γ : ℂ) • u s‖ = γ * ‖u s‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ]
      have e2 := A₀.le_opNorm (u s)
      have e3 : ‖Complex.exp (-(γ * τ)) • A₁ (u (s - τ))‖ ≤ ‖A₁‖ * ‖u (s - τ)‖ := by
        rw [norm_smul]
        calc _ ≤ 1 * ‖A₁ (u (s - τ))‖ := by gcongr
          _ ≤ _ := by rw [one_mul]; exact A₁.le_opNorm _
      have e4 : ‖-((γ : ℂ) • u s) + A₀ (u s) + Complex.exp (-(γ * τ)) • A₁ (u (s - τ)) + f s‖ ≤
          ‖(γ : ℂ) • u s‖ + ‖A₀ (u s)‖ + ‖Complex.exp (-(γ * τ)) • A₁ (u (s - τ))‖ + ‖f s‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add₃_le.trans ?_) le_rfl)
        rw [norm_neg]
      have p1 : 0 ≤ ‖A₁‖ * ‖u s‖ := by positivity
      have p2 : 0 ≤ (γ + ‖A₀‖) * ‖u (s - τ)‖ := by positivity
      rw [ha]
      nlinarith
    have h3 : ‖u' s‖ ^ 2 ≤ ((γ + a) * ‖u s‖ + (γ + a) * ‖u (s - τ)‖ + ‖f s‖) ^ 2 := by gcongr
    refine h3.trans ?_
    nlinarith [sq_nonneg ((γ + a) * ‖u s‖ - (γ + a) * ‖u (s - τ)‖),
      sq_nonneg ((γ + a) * ‖u s‖ - ‖f s‖), sq_nonneg ((γ + a) * ‖u (s - τ)‖ - ‖f s‖)]
  have hu'2 : MemLp u' 2 := by
    have h : MemLp (fun s => -((γ : ℂ) • u s) + A₀ (u s) +
        Complex.exp (-(γ * τ)) • A₁ (u (s - τ)) + f s) 2 :=
      (((hu2.const_smul (γ : ℂ)).neg.add (A₀.comp_memLp' hu2)).add
        ((A₁.comp_memLp' hud2).const_smul _)).add hf2
    refine h.congr_norm hu'm (Eventually.of_forall fun s => ?_)
    congr 1
    simp only [hf]
    abel
  have hu'I : ∫ s, ‖u' s‖ ^ 2 ≤ 6 * (γ + a) ^ 2 * U + 3 * (3 * J + 6 * κ ^ 2 * U) := by
    calc ∫ s, ‖u' s‖ ^ 2 ≤ ∫ s, (3 * (γ + a) ^ 2 * ‖u s‖ ^ 2 +
          (3 * (γ + a) ^ 2 * ‖u (s - τ)‖ ^ 2 + 3 * ‖f s‖ ^ 2)) :=
          integral_mono (hu'2.integrable_norm_pow (by norm_num))
            ((su.const_mul _).add ((sud.const_mul _).add (sf.const_mul _))) hu'b
      _ = 3 * (γ + a) ^ 2 * U + (3 * (γ + a) ^ 2 * U + 3 * ∫ s, ‖f s‖ ^ 2) := by
          rw [integral_three su sud sf, hUd]
      _ ≤ _ := by linarith
  have hfin := norm_sq_le_integral hc hd hu2 hu'2 t
  refine hfin.trans ?_
  have hq : 0 ≤ 1 + 6 * (γ + a) ^ 2 + 18 * κ ^ 2 := by positivity
  calc U + ∫ s, ‖u' s‖ ^ 2 ≤ (1 + 6 * (γ + a) ^ 2 + 18 * κ ^ 2) * U + 9 * J := by linarith
    _ ≤ (1 + 6 * (γ + a) ^ 2 + 18 * κ ^ 2) * (6 * C ^ 2 * J) + 9 * J := by gcongr
    _ = _ := by rw [growthK]; ring

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem exists_resolvent_bound {A₀ A₁ : V →L[ℂ] V} {τ : ℝ} (hτ : 0 ≤ τ) {Z : Set ℂ}
    (hZ : IsClosed Z) (hZ0 : ∀ z ∈ Z, 0 ≤ z.re)
    (hinj : ∀ z ∈ Z, ∀ v, charOp A₀ A₁ τ z v = 0 → v = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ Z, ∀ v, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ z v‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  set a := ‖A₀‖ + ‖A₁‖ with ha
  have hcont : Continuous fun p : ℂ × V => ‖charOp A₀ A₁ τ p.1 p.2‖ := by
    unfold charOp
    fun_prop
  set S : Set (ℂ × V) := (Z ∩ Metric.closedBall 0 (a + 1)) ×ˢ Metric.sphere (0 : V) 1 with hS
  have hSc : IsCompact S :=
    ((isCompact_closedBall _ _).inter_left hZ).prod (isCompact_sphere _ _)
  have hpos : ∃ m, 0 < m ∧ ∀ p ∈ S, m ≤ ‖charOp A₀ A₁ τ p.1 p.2‖ := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by simp [he] at hp⟩
    · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne hcont.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun q hq => hmin hq⟩
      have := hinj _ hp.1.1 _ h0
      have h1 := hp.2
      rw [this] at h1
      simp at h1
  obtain ⟨m, hm, hmS⟩ := hpos
  refine ⟨max 1 (1 / m), by positivity, fun z hz v => ?_⟩
  by_cases hza : ‖z‖ ≤ a + 1
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    set c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with hc
    have hcn : ‖c‖ = ‖v‖⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (z, c • v) ∈ S := by
      refine ⟨⟨hz, by simpa using hza⟩, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, hcn, inv_mul_cancel₀ hv0.ne']
    have h2 := hmS _ h1
    have h3 : charOp A₀ A₁ τ z (c • v) = c • charOp A₀ A₁ τ z v := by
      simp only [charOp, map_smul, smul_sub]
      rw [smul_comm z c, smul_comm (Complex.exp _) c]
    simp only [h3, norm_smul, hcn] at h2
    rw [inv_mul_eq_div, le_div_iff₀ hv0] at h2
    calc ‖v‖ ≤ 1 / m * ‖charOp A₀ A₁ τ z v‖ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · push Not at hza
    have he : ‖Complex.exp (-(z * τ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ z.re * τ := mul_nonneg (hZ0 z hz) hτ
      simpa using this
    have h1 : ‖z‖ * ‖v‖ ≤ ‖charOp A₀ A₁ τ z v‖ + ‖A₀‖ * ‖v‖ + ‖A₁‖ * ‖v‖ := by
      have h2 : z • v = charOp A₀ A₁ τ z v + A₀ v + Complex.exp (-(z * τ)) • A₁ v := by
        unfold charOp; abel
      rw [← norm_smul, h2]
      refine norm_add₃_le.trans (add_le_add (add_le_add le_rfl (A₀.le_opNorm v)) ?_)
      rw [norm_smul]
      calc _ ≤ 1 * (‖A₁‖ * ‖v‖) := by gcongr; exact A₁.le_opNorm v
        _ = _ := one_mul _
    have h2 : ‖v‖ ≤ ‖charOp A₀ A₁ τ z v‖ := by nlinarith [norm_nonneg v]
    calc ‖v‖ ≤ 1 * ‖charOp A₀ A₁ τ z v‖ := by linarith
      _ ≤ _ := by gcongr; exact le_max_left _ _

end

section

private theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ => Real.exp (-(c * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 ht)]
    ring_nf
  · refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 ht)]
    ring_nf

private theorem memLp_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    MemLp (fun t : ℝ => Real.exp (-(c * |t|))) 2 := by
  refine (memLp_two_iff_integrable_sq
    (integrable_exp_neg_mul_abs hc).aestronglyMeasurable).2 ?_
  refine (integrable_exp_neg_mul_abs (c := 2 * c) (by positivity)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The weight `1 / (e^{at} + ρ e^{bt})`. -/
private noncomputable def wt (a b ρ t : ℝ) : ℝ := (Real.exp (a * t) + ρ * Real.exp (b * t))⁻¹

private theorem wt_pos {a b ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 0 < wt a b ρ t := by
  unfold wt; positivity

private theorem wt_le_left {a b ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : wt a b ρ t ≤ Real.exp (-(a * t)) := by
  rw [wt, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))

private theorem wt_le_right {a b ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    wt a b ρ t ≤ ρ⁻¹ * Real.exp (-(b * t)) := by
  rw [wt, Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem hasDerivAt_wt {a b ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (t : ℝ) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ HasDerivAt (wt a b ρ) (-(m * wt a b ρ t)) t := by
  set D := Real.exp (a * t) + ρ * Real.exp (b * t) with hD
  have hD0 : 0 < D := by positivity
  have e : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
    intro c
    have h1 : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact h1.exp
  refine ⟨(a * Real.exp (a * t) + b * (ρ * Real.exp (b * t))) / D, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hD0, hD]
    have : a * (ρ * Real.exp (b * t)) ≤ b * (ρ * Real.exp (b * t)) := by gcongr
    linarith
  · rw [div_le_iff₀ hD0, hD]
    have : a * Real.exp (a * t) ≤ b * Real.exp (a * t) := by gcongr
    linarith
  · have h : HasDerivAt (wt a b ρ)
        (-(Real.exp (a * t) * a + ρ * (Real.exp (b * t) * b)) / D ^ 2) t :=
      ((e a).add ((e b).const_mul ρ)).inv hD0.ne'
    convert h using 1
    rw [show wt a b ρ t = D⁻¹ from rfl]
    field_simp

private theorem wt_shift {a b ρ τ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ) (t : ℝ) :
    ∃ q, Real.exp (-(b * τ)) ≤ q ∧ q ≤ Real.exp (-(a * τ)) ∧
      wt a b ρ t = q * wt a b ρ (t - τ) := by
  set D := Real.exp (a * t) + ρ * Real.exp (b * t) with hD
  set D' := Real.exp (a * (t - τ)) + ρ * Real.exp (b * (t - τ)) with hD'
  have hD0 : 0 < D := by positivity
  have hD'0 : 0 < D' := by positivity
  have e : ∀ c : ℝ, Real.exp (c * (t - τ)) = Real.exp (-(c * τ)) * Real.exp (c * t) := by
    intro c
    rw [← Real.exp_add]
    congr 1
    ring
  have hle : Real.exp (-(b * τ)) ≤ Real.exp (-(a * τ)) := by gcongr
  refine ⟨D' / D, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hD0, hD, hD', e a, e b]
    have : Real.exp (-(b * τ)) * Real.exp (a * t) ≤ Real.exp (-(a * τ)) * Real.exp (a * t) := by
      gcongr
    linarith
  · rw [div_le_iff₀ hD0, hD, hD', e a, e b]
    have : ρ * (Real.exp (-(b * τ)) * Real.exp (b * t)) ≤
        ρ * (Real.exp (-(a * τ)) * Real.exp (b * t)) := by gcongr
    linarith
  · simp only [wt, ← hD, ← hD']
    field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The integral of the square of `e^{-|s|}`. -/
private noncomputable def massZ : ℝ := ∫ s : ℝ, Real.exp (-(1 * |s|)) ^ 2

private theorem descent_step {A₀ A₁ : V →L[ℂ] V} {τ C h κ κ₁ Γ' M Bp Bn γ : ℝ} (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ)
    (hres : ∀ ω : ℝ, ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ (γ + ω * Complex.I) v‖)
    (h0 : 0 < h) (hκ0 : 0 ≤ κ) (hκ₁ : 12 * C ^ 2 * κ₁ ^ 2 ≤ 1) (k1 : h + κ ≤ κ₁)
    (k2 : (Real.exp (h * τ) - 1) * ‖A₁‖ + κ * Real.exp (h * τ) ≤ κ₁) (hΓ : γ + h + 1 ≤ Γ')
    (hM : 0 ≤ M) {y y' : ℝ → V} (hc : Continuous y)
    (hd : ∀ t, HasDerivWithinAt y (y' t) (Ici t) t)
    (hb : ∀ t, ‖y' t - A₀ (y t) - A₁ (y (t - τ))‖ ≤
      M * Real.exp (-(Γ' * |t|)) + κ * (‖y t‖ + ‖y (t - τ)‖))
    (hpos : ∀ t, 0 ≤ t → ‖y t‖ ≤ Bp * Real.exp (γ * t))
    (hneg : ∀ t ≤ 0, ‖y t‖ ≤ Bn * Real.exp (Γ' * t)) (t : ℝ) :
    ‖y t‖ ≤ √(growthK C (‖A₀‖ + ‖A₁‖) κ₁ γ * massZ) * M * Real.exp ((γ - h) * t) := by
  set a := γ - h with ha
  set b := γ + h with hb'
  have hab : a ≤ b := by linarith
  have hκ₁0 : 0 ≤ κ₁ := by linarith
  set Q := √(growthK C (‖A₀‖ + ‖A₁‖) κ₁ γ * massZ) * M with hQ
  have hBp : 0 ≤ Bp := by simpa using (norm_nonneg _).trans (hpos 0 le_rfl)
  have hBn : 0 ≤ Bn := by simpa using (norm_nonneg _).trans (hneg 0 le_rfl)
  have main : ∀ ρ, 0 < ρ → ∀ t, wt a b ρ t * ‖y t‖ ≤ Q := by
    intro ρ hρ t
    choose m hma hmb hmd using fun t => hasDerivAt_wt hab hρ t
    choose q hqb hqa hqw using fun t => wt_shift hab hρ hτ t
    set w := wt a b ρ with hw
    have hw0 : ∀ t, 0 < w t := wt_pos hρ
    set u : ℝ → V := fun t => (w t : ℂ) • y t with hu
    set u' : ℝ → V := fun t => (w t : ℂ) • y' t + ((-(m t * w t) : ℝ) : ℂ) • y t with hu'
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hmd t).continuousAt
    have huc : Continuous u := (Complex.continuous_ofReal.comp hwc).smul hc
    have hun : ∀ t, ‖u t‖ = w t * ‖y t‖ := by
      intro t
      rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 t).le]
    have hud : ∀ t, HasDerivWithinAt u (u' t) (Ici t) t := fun t =>
      ((hmd t).ofReal_comp.hasDerivWithinAt).smul (hd t)
    have hubd : ∀ t, ‖u t‖ ≤ (ρ⁻¹ * Bp + Bn) * Real.exp (-(h * |t|)) := by
      intro t
      rw [hun]
      rcases le_total 0 t with ht | ht
      · have h1 := hpos t ht
        have h2 := wt_le_right (a := a) (b := b) hρ t
        calc w t * ‖y t‖ ≤ ρ⁻¹ * Real.exp (-(b * t)) * (Bp * Real.exp (γ * t)) := by gcongr
          _ = ρ⁻¹ * Bp * Real.exp (-(h * |t|)) := by
              rw [abs_of_nonneg ht, show -(h * t) = -(b * t) + γ * t by rw [hb']; ring,
                Real.exp_add]
              ring
          _ ≤ _ := by gcongr; linarith
      · have h1 := hneg t ht
        have h2 := wt_le_left (a := a) (b := b) hρ t
        calc w t * ‖y t‖ ≤ Real.exp (-(a * t)) * (Bn * Real.exp (Γ' * t)) := by gcongr
          _ = Bn * Real.exp (-(a * t) + Γ' * t) := by rw [Real.exp_add]; ring
          _ ≤ Bn * Real.exp (-(h * |t|)) := by
              gcongr
              rw [abs_of_nonpos ht, ha]
              nlinarith
          _ ≤ _ := by
              gcongr
              have : 0 ≤ ρ⁻¹ * Bp := by positivity
              linarith
    have hu1 : Integrable u := ((integrable_exp_neg_mul_abs h0).const_mul _).mono'
      huc.aestronglyMeasurable (Eventually.of_forall hubd)
    have hu2 : MemLp u 2 := ((memLp_exp_neg_mul_abs h0).const_mul _).mono'
      huc.aestronglyMeasurable (Eventually.of_forall hubd)
    have hg1 : Integrable fun t : ℝ => M * Real.exp (-(1 * |t|)) :=
      (integrable_exp_neg_mul_abs one_pos).const_mul M
    have hg2 : MemLp (fun t : ℝ => M * Real.exp (-(1 * |t|))) 2 :=
      (memLp_exp_neg_mul_abs one_pos).const_mul M
    have hbound : ∀ t, ‖u' t + (γ : ℂ) • u t - A₀ (u t) -
        Complex.exp (-(γ * τ)) • A₁ (u (t - τ))‖ ≤
        M * Real.exp (-(1 * |t|)) + κ₁ * (‖u t‖ + ‖u (t - τ)‖) := by
      intro t
      have hwy : (w t : ℂ) • y (t - τ) = (q t : ℂ) • u (t - τ) := by
        rw [hu, smul_smul, hqw t]
        push_cast
        rfl
      have heq : u' t + (γ : ℂ) • u t - A₀ (u t) - Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) =
          (w t : ℂ) • (y' t - A₀ (y t) - A₁ (y (t - τ))) + ((γ - m t : ℝ) : ℂ) • u t +
            ((q t - Real.exp (-(γ * τ)) : ℝ) : ℂ) • A₁ (u (t - τ)) := by
        have h1 : (w t : ℂ) • A₁ (y (t - τ)) = (q t : ℂ) • A₁ (u (t - τ)) := by
          rw [← map_smul, hwy, map_smul]
        have h2 : ((Real.exp (-(γ * τ)) : ℝ) : ℂ) = Complex.exp (-(γ * τ)) := by push_cast; rfl
        rw [smul_sub, smul_sub, h1, Complex.ofReal_sub (q t), h2, sub_smul (q t : ℂ),
          Complex.ofReal_sub γ, sub_smul (γ : ℂ)]
        simp only [hu, hu', map_smul, smul_smul]
        push_cast
        rw [neg_smul]
        abel
      have hqn : |q t - Real.exp (-(γ * τ))| ≤ Real.exp (h * τ) - 1 := by
        have e1 : Real.exp (-(a * τ)) = Real.exp (-(γ * τ)) * Real.exp (h * τ) := by
          rw [← Real.exp_add]; congr 1; rw [ha]; ring
        have e2 : Real.exp (-(b * τ)) = Real.exp (-(γ * τ)) * Real.exp (-(h * τ)) := by
          rw [← Real.exp_add]; congr 1; rw [hb']; ring
        have e3 : Real.exp (-(γ * τ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ hτ))
        have e4 : 1 ≤ Real.exp (h * τ) := Real.one_le_exp (by positivity)
        have e5 : Real.exp (-(h * τ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        have e6 : 0 < Real.exp (-(γ * τ)) := Real.exp_pos _
        have e7 : 2 ≤ Real.exp (h * τ) + Real.exp (-(h * τ)) := by
          linarith [Real.add_one_le_exp (h * τ), Real.add_one_le_exp (-(h * τ))]
        have h1 := hqb t
        have h2 := hqa t
        rw [e2] at h1
        rw [e1] at h2
        rw [abs_le]
        constructor <;> nlinarith
      have hqu : q t ≤ Real.exp (h * τ) := by
        refine (hqa t).trans (Real.exp_le_exp.2 ?_)
        rw [ha]
        nlinarith [mul_nonneg hγ hτ]
      have hmh : |γ - m t| ≤ h := by
        rw [abs_le]
        constructor
        · linarith [hmb t]
        · linarith [hma t]
      have hwτ : w t * ‖y (t - τ)‖ = q t * ‖u (t - τ)‖ := by
        rw [hun, hqw t]; ring
      have hwM : w t * (M * Real.exp (-(Γ' * |t|))) ≤ M * Real.exp (-(1 * |t|)) := by
        have h2 := wt_le_left (a := a) (b := b) hρ t
        calc w t * (M * Real.exp (-(Γ' * |t|))) ≤
              Real.exp (-(a * t)) * (M * Real.exp (-(Γ' * |t|))) := by gcongr
          _ = M * Real.exp (-(a * t) + -(Γ' * |t|)) := by rw [Real.exp_add]; ring
          _ ≤ _ := by
              gcongr
              have h3 : -(a * t) ≤ |a| * |t| := by
                rw [← abs_mul]; exact neg_le_abs _
              have h4 : |a| ≤ Γ' - 1 := by
                rw [abs_le]; constructor <;> linarith
              nlinarith [abs_nonneg t]
      rw [heq]
      have n1 : ‖(w t : ℂ) • (y' t - A₀ (y t) - A₁ (y (t - τ)))‖ ≤
          M * Real.exp (-(1 * |t|)) + κ * (‖u t‖ + Real.exp (h * τ) * ‖u (t - τ)‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 t).le]
        calc _ ≤ w t * (M * Real.exp (-(Γ' * |t|)) + κ * (‖y t‖ + ‖y (t - τ)‖)) :=
              mul_le_mul_of_nonneg_left (hb t) (hw0 t).le
          _ = w t * (M * Real.exp (-(Γ' * |t|))) + κ * (w t * ‖y t‖ + w t * ‖y (t - τ)‖) := by
              ring
          _ ≤ _ := by
              rw [hwτ, ← hun]
              gcongr
      have n2 : ‖((γ - m t : ℝ) : ℂ) • u t‖ ≤ h * ‖u t‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
      have n3 : ‖((q t - Real.exp (-(γ * τ)) : ℝ) : ℂ) • A₁ (u (t - τ))‖ ≤
          (Real.exp (h * τ) - 1) * (‖A₁‖ * ‖u (t - τ)‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hqn (A₁.le_opNorm _) (norm_nonneg _) ((abs_nonneg _).trans hqn)
      refine (norm_add₃_le).trans ((add_le_add (add_le_add n1 n2) n3).trans ?_)
      have p1 := mul_le_mul_of_nonneg_right k1 (norm_nonneg (u t))
      have p2 := mul_le_mul_of_nonneg_right k2 (norm_nonneg (u (t - τ)))
      linarith
    have hfin := absorb hγ hres hκ₁ huc hud hu1 hu2 hg1 hg2 hbound hτ t
    have hI : ∫ s : ℝ, (M * Real.exp (-(1 * |s|))) ^ 2 = M ^ 2 * massZ := by
      rw [massZ, ← integral_const_mul]
      congr 1
      ext s
      ring
    rw [hI, hun] at hfin
    rw [hQ]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h2 : 0 ≤ massZ := integral_nonneg fun s => by positivity
    have h3 : 0 ≤ growthK C (‖A₀‖ + ‖A₁‖) κ₁ γ := by unfold growthK; positivity
    rw [mul_pow _ M, Real.sq_sqrt (by positivity)]
    linarith
  have hlim : Tendsto (fun ρ : ℝ => Q * (Real.exp (a * t) + ρ * Real.exp (b * t))) (𝓝[>] 0)
      (𝓝 (Q * Real.exp (a * t))) := by
    have : Continuous fun ρ : ℝ => Q * (Real.exp (a * t) + ρ * Real.exp (b * t)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : 0 < ρ := hρ
  have h1 := main ρ hρ' t
  rw [wt, inv_mul_le_iff₀ (by positivity)] at h1
  linarith

private theorem descent {A₀ A₁ : V →L[ℂ] V} {τ C : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hres : ∀ z : ℂ, 0 ≤ z.re → ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ z v‖) (Γ₀ : ℝ) :
    ∃ h κ K Γ' : ℝ, 0 < h ∧ 0 < κ ∧ 0 ≤ K ∧ 0 < Γ' ∧ ∀ (M : ℝ) (y y' : ℝ → V) (Bp Bn : ℝ), 0 ≤ M →
      Continuous y → (∀ t, HasDerivWithinAt y (y' t) (Ici t) t) →
      (∀ t, ‖y' t - A₀ (y t) - A₁ (y (t - τ))‖ ≤
        M * Real.exp (-(Γ' * |t|)) + κ * (‖y t‖ + ‖y (t - τ)‖)) →
      (∀ t, 0 ≤ t → ‖y t‖ ≤ Bp * Real.exp (Γ₀ * t)) →
      (∀ t ≤ 0, ‖y t‖ ≤ Bn * Real.exp (Γ' * t)) →
      ∀ t, ‖y t‖ ≤ K * M * Real.exp (-(h * t)) := by
  set κ₁ := 1 / (4 * (C + 1)) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁1 : 12 * C ^ 2 * κ₁ ^ 2 ≤ 1 := by
    rw [hκ₁, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    nlinarith
  set E := Real.exp τ with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hτ
  set κ := κ₁ / (4 * E) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκE : κ * E = κ₁ / 4 := by rw [hκ]; field_simp
  set c := 1 + τ * E * ‖A₁‖ with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ τ * E * ‖A₁‖ := by positivity
    linarith
  set h := min 1 (κ₁ / (4 * c)) with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 := min_le_left _ _
  have hhc : h * c ≤ κ₁ / 4 := by
    have : h ≤ κ₁ / (4 * c) := min_le_right _ _
    calc h * c ≤ κ₁ / (4 * c) * c := by gcongr
      _ = κ₁ / 4 := by field_simp
  have hexp : Real.exp (h * τ) ≤ E := Real.exp_le_exp.2 (by nlinarith)
  have hexp1 : Real.exp (h * τ) - 1 ≤ h * τ * E := by
    have h2 := Real.add_one_le_exp (-(h * τ))
    have h3 : Real.exp (h * τ) * Real.exp (-(h * τ)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (h * τ) - 1 ≤ h * τ * Real.exp (h * τ) := by
      nlinarith [Real.exp_pos (h * τ)]
    refine h4.trans ?_
    gcongr
  have k1 : h + κ ≤ κ₁ := by nlinarith
  have k2 : (Real.exp (h * τ) - 1) * ‖A₁‖ + κ * Real.exp (h * τ) ≤ κ₁ := by
    have e1 : (Real.exp (h * τ) - 1) * ‖A₁‖ ≤ h * τ * E * ‖A₁‖ := by gcongr
    have e2 : κ * Real.exp (h * τ) ≤ κ * E := by gcongr
    have e3 : h * τ * E * ‖A₁‖ ≤ h * c := by rw [hc]; nlinarith
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (Γ₀ / h)
  have hN' : Γ₀ ≤ N * h := by rwa [div_le_iff₀ h0] at hN
  refine ⟨h, κ, √(growthK C (‖A₀‖ + ‖A₁‖) κ₁ 0 * massZ), N * h + h + 1, h0, hκ0,
    Real.sqrt_nonneg _, by positivity, fun M y y' Bp Bn hM hyc hyd hyb hypos hyneg t => ?_⟩
  have hline : ∀ γ : ℝ, 0 ≤ γ → ∀ ω : ℝ, ∀ v : V,
      ‖v‖ ≤ C * ‖charOp A₀ A₁ τ (γ + ω * Complex.I) v‖ := fun γ hγ ω v =>
    hres _ (by simpa using hγ) v
  have hBp : 0 ≤ Bp := by simpa using (norm_nonneg _).trans (hypos 0 le_rfl)
  have hind : ∀ k ≤ N, ∃ B, ∀ t, 0 ≤ t → ‖y t‖ ≤ B * Real.exp (((N - k : ℕ) : ℝ) * h * t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Bp, fun t ht => (hypos t ht).trans ?_⟩
      gcongr
      simpa using hN'
    | succ k ih =>
      intro hk
      obtain ⟨B, hB⟩ := ih (by omega)
      have hγ : (0 : ℝ) ≤ ((N - k : ℕ) : ℝ) * h := by positivity
      refine ⟨√(growthK C (‖A₀‖ + ‖A₁‖) κ₁ (((N - k : ℕ) : ℝ) * h) * massZ) * M,
        fun t _ => (descent_step hτ hγ (hline _ hγ) h0 hκ0.le hκ₁1 k1 k2 ?_ hM hyc hyd hyb
        hB hyneg t).trans (le_of_eq ?_)⟩
      · have : ((N - k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
        nlinarith
      · congr 2
        have : ((N - k : ℕ) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) + 1 := by
          have : N - k = N - (k + 1) + 1 := by omega
          rw [this]; push_cast; ring
        rw [this]
        ring
  obtain ⟨B, hB⟩ := hind N le_rfl
  have := descent_step hτ le_rfl (hline 0 le_rfl) h0 hκ0.le hκ₁1 k1 k2
    (by have : (0 : ℝ) ≤ N * h := by positivity
        linarith) hM hyc hyd hyb (Bp := B) (fun t ht => by simpa using hB t ht) hyneg t
  refine this.trans (le_of_eq ?_)
  congr 2
  ring

end

section

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Picard operator of `x'(t) = F (x(t)) (x(t - σ(x(t))))` with history `φ`. -/
private noncomputable def picardOp (F : E → E → E) (σ : E → ℝ) (φ x : ℝ → E) (t : ℝ) : E :=
  φ (min t 0) + ∫ s in (0 : ℝ)..max t 0, F (x s) (x (s - σ (x s)))

/-- The paths on which the Picard operator is iterated: history `φ`, an exponential bound, and a
Lipschitz bound on every half line `(-∞, T]`. -/
private structure Adm (φ : ℝ → E) (K B L : ℝ) (x : ℝ → E) : Prop where
  hist : ∀ t ≤ 0, x t = φ t
  bound : ∀ t, ‖x t‖ ≤ (B + 1) * Real.exp (3 * K * max t 0)
  lip : ∀ T, 0 ≤ T → ∀ s ≤ T, ∀ t ≤ T,
    ‖x t - x s‖ ≤ (L + 3 * K * ((B + 1) * Real.exp (3 * K * T))) * |t - s|

variable {F : E → E → E} {σ : E → ℝ} {φ x y : ℝ → E} {K B L : ℝ}

omit [NormedSpace ℝ E] in
private theorem Adm.continuous (h : Adm φ K B L x) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  set T := max t 0 + 1 with hT
  have hT0 : 0 ≤ T := by positivity
  have htT : t < T := by linarith [le_max_left t 0]
  set M := L + 3 * K * ((B + 1) * Real.exp (3 * K * T))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s => M * |s - t|) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s => M * |s - t| := by fun_prop
    simpa using this.tendsto t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Iio_mem_nhds htT] with s hs
  exact h.lip T hT0 t htT.le s (le_of_lt hs)

omit [NormedSpace ℝ E] in
private theorem Adm.bound_le (h : Adm φ K B L x) (hK : 0 ≤ K) (hB : 0 ≤ B) {s T : ℝ} (hT : 0 ≤ T)
    (hs : s ≤ T) : ‖x s‖ ≤ (B + 1) * Real.exp (3 * K * T) := by
  refine (h.bound s).trans ?_
  have : max s 0 ≤ T := max_le hs hT
  gcongr

omit [NormedSpace ℝ E] in
private theorem Adm.field_le (h : Adm φ K B L x) (hK : 0 ≤ K) (hB : 0 ≤ B) (hσ : ∀ x, 0 ≤ σ x)
    (hF : ∀ x y, ‖F x y‖ ≤ K * (1 + ‖x‖ + ‖y‖)) {s T : ℝ} (hT : 0 ≤ T) (hs : s ≤ T) :
    ‖F (x s) (x (s - σ (x s)))‖ ≤ 3 * K * ((B + 1) * Real.exp (3 * K * T)) := by
  have h1 := h.bound_le hK hB hT hs
  have h2 := h.bound_le hK hB hT (show s - σ (x s) ≤ T by linarith [hσ (x s)])
  have h3 : 1 ≤ (B + 1) * Real.exp (3 * K * T) := by
    have : 1 ≤ Real.exp (3 * K * T) := Real.one_le_exp (by positivity)
    nlinarith
  refine (hF _ _).trans ?_
  nlinarith

omit [NormedSpace ℝ E] in
private theorem Adm.continuous_field (h : Adm φ K B L x)
    (hFc : Continuous fun p : E × E => F p.1 p.2)
    (hσc : Continuous σ) : Continuous fun s => F (x s) (x (s - σ (x s))) := by
  have := h.continuous
  exact hFc.comp (this.prodMk (this.comp (continuous_id.sub (hσc.comp this))))

private theorem Adm.picard [CompleteSpace E] (h : Adm φ K B L x) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hσ : ∀ x, 0 ≤ σ x)
    (hF : ∀ x y, ‖F x y‖ ≤ K * (1 + ‖x‖ + ‖y‖)) (hFc : Continuous fun p : E × E => F p.1 p.2)
    (hσc : Continuous σ) (hφB : ∀ t ≤ 0, ‖φ t‖ ≤ B)
    (hφL : ∀ s ≤ 0, ∀ t ≤ 0, ‖φ t - φ s‖ ≤ L * |t - s|) (hL : 0 ≤ L) :
    Adm φ K B L (picardOp F σ φ x) := by
  have hgc := h.continuous_field hFc hσc
  refine ⟨fun t ht => ?_, fun t => ?_, fun T hT s hs t ht => ?_⟩
  · simp [picardOp, min_eq_left ht, max_eq_right ht]
  · set r := max t 0 with hr
    have hr0 : 0 ≤ r := le_max_right _ _
    have hexp : ∀ s, HasDerivAt (fun s => (B + 1) * Real.exp (3 * K * s))
        (3 * K * ((B + 1) * Real.exp (3 * K * s))) s := by
      intro s
      have h1 : HasDerivAt (fun s => 3 * K * s) (3 * K) s := by
        simpa using (hasDerivAt_id s).const_mul (3 * K)
      convert (h1.exp).const_mul (B + 1) using 1
      ring
    have hI : ‖∫ s in (0 : ℝ)..r, F (x s) (x (s - σ (x s)))‖ ≤
        ∫ s in (0 : ℝ)..r, 3 * K * ((B + 1) * Real.exp (3 * K * s)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr0
        (Eventually.of_forall fun s hs => ?_)
        ((by fun_prop : Continuous fun s => 3 * K * ((B + 1) * Real.exp (3 * K * s)))
          |>.intervalIntegrable _ _)
      exact h.field_le hK hB hσ hF hs.1.le le_rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hexp s)
      ((by fun_prop : Continuous fun s => 3 * K * ((B + 1) * Real.exp (3 * K * s)))
        |>.intervalIntegrable _ _)] at hI
    have hφ := hφB (min t 0) (min_le_right _ _)
    calc ‖picardOp F σ φ x t‖ ≤ ‖φ (min t 0)‖ + _ := norm_add_le _ _
      _ ≤ B + ((B + 1) * Real.exp (3 * K * r) - (B + 1) * Real.exp (3 * K * 0)) := by gcongr
      _ ≤ _ := by simp; linarith
  · have h1 := hφL (min s 0) (min_le_right _ _) (min t 0) (min_le_right _ _)
    have h2 : ‖∫ v in (max s 0)..(max t 0), F (x v) (x (v - σ (x v)))‖ ≤
        3 * K * ((B + 1) * Real.exp (3 * K * T)) * |max t 0 - max s 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      refine h.field_le hK hB hσ hF hT ?_
      rcases mem_uIoc.1 hv with hv | hv
      · exact hv.2.trans (max_le ht hT)
      · exact hv.2.trans (max_le hs hT)
    have h3 : |min t 0 - min s 0| ≤ |t - s| := by
      simpa using abs_min_sub_min_le_max t 0 s 0
    have h4 : |max t 0 - max s 0| ≤ |t - s| := by
      simpa using abs_max_sub_max_le_max t 0 s 0
    have heq : picardOp F σ φ x t - picardOp F σ φ x s = (φ (min t 0) - φ (min s 0)) +
        ∫ v in (max s 0)..(max t 0), F (x v) (x (v - σ (x v))) := by
      rw [← intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable 0 _)
        (hgc.intervalIntegrable 0 _)]
      simp only [picardOp]
      abel
    rw [heq]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ L * |t - s| + 3 * K * ((B + 1) * Real.exp (3 * K * T)) * |t - s| := by
          refine add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ = _ := by ring

private theorem picard_contract (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L) (hσ : ∀ x, 0 ≤ σ x)
    (hFc : Continuous fun p : E × E => F p.1 p.2) (hσc : Continuous σ)
    (hlip : ∀ R, ∃ ℓ, 0 ≤ ℓ ∧ ∀ a b a' b', ‖a‖ ≤ R → ‖b‖ ≤ R → ‖a'‖ ≤ R → ‖b'‖ ≤ R →
      ‖F a b - F a' b'‖ ≤ ℓ * (‖a - a'‖ + ‖b - b'‖) ∧ |σ a - σ a'| ≤ ℓ * ‖a - a'‖)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ m, 0 < m ∧ ∀ x y, Adm φ K B L x → Adm φ K B L y → ∀ D,
      (∀ s ≤ T, ‖x s - y s‖ ≤ D * Real.exp (m * max s 0)) →
      ∀ t ≤ T, ‖picardOp F σ φ x t - picardOp F σ φ y t‖ ≤ D / 2 * Real.exp (m * max t 0) := by
  set R := (B + 1) * Real.exp (3 * K * T) with hR
  obtain ⟨ℓ, hℓ, hl⟩ := hlip R
  set Λ := L + 3 * K * R with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set p := ℓ * (2 + Λ * ℓ) with hp
  have hp0 : 0 ≤ p := by positivity
  refine ⟨2 * p + 1, by positivity, fun x y hx hy D hD t ht => ?_⟩
  set m := 2 * p + 1 with hm
  have hm0 : 0 < m := by positivity
  set r := max t 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hrT : r ≤ T := max_le ht hT
  have hD0 : 0 ≤ D := by
    have := (norm_nonneg _).trans (hD 0 hT)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hpt : ∀ s, 0 ≤ s → s ≤ T → ‖F (x s) (x (s - σ (x s))) - F (y s) (y (s - σ (y s)))‖ ≤
      p * (D * Real.exp (m * s)) := by
    intro s hs hsT
    have hxs := hx.bound_le hK hB hT hsT
    have hys := hy.bound_le hK hB hT hsT
    have h1x : s - σ (x s) ≤ T := by linarith [hσ (x s)]
    have h1y : s - σ (y s) ≤ T := by linarith [hσ (y s)]
    obtain ⟨hF1, hσ1⟩ := hl _ _ _ _ hxs (hx.bound_le hK hB hT h1x) hys (hy.bound_le hK hB hT h1y)
    have h2 : ‖x s - y s‖ ≤ D * Real.exp (m * s) := by simpa [max_eq_left hs] using hD s hsT
    have h3 : ‖x (s - σ (x s)) - y (s - σ (x s))‖ ≤ D * Real.exp (m * s) := by
      refine (hD _ h1x).trans ?_
      have : max (s - σ (x s)) 0 ≤ s := max_le (by linarith [hσ (x s)]) hs
      gcongr
    have h4 : ‖y (s - σ (x s)) - y (s - σ (y s))‖ ≤ Λ * (ℓ * ‖x s - y s‖) := by
      refine (hy.lip T hT _ h1y _ h1x).trans ?_
      have : |s - σ (x s) - (s - σ (y s))| ≤ ℓ * ‖x s - y s‖ := by
        rw [show s - σ (x s) - (s - σ (y s)) = -(σ (x s) - σ (y s)) by ring, abs_neg]
        exact hσ1
      gcongr
    have h5 : ‖x (s - σ (x s)) - y (s - σ (y s))‖ ≤ (1 + Λ * ℓ) * (D * Real.exp (m * s)) := by
      calc _ ≤ ‖x (s - σ (x s)) - y (s - σ (x s))‖ + ‖y (s - σ (x s)) - y (s - σ (y s))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D * Real.exp (m * s) + Λ * (ℓ * (D * Real.exp (m * s))) := by
            refine add_le_add h3 (h4.trans ?_)
            gcongr
        _ = _ := by ring
    calc _ ≤ ℓ * (‖x s - y s‖ + ‖x (s - σ (x s)) - y (s - σ (y s))‖) := hF1
      _ ≤ ℓ * (D * Real.exp (m * s) + (1 + Λ * ℓ) * (D * Real.exp (m * s))) := by gcongr
      _ = _ := by rw [hp]; ring
  have hsub : picardOp F σ φ x t - picardOp F σ φ y t =
      ∫ s in (0 : ℝ)..r, (F (x s) (x (s - σ (x s))) - F (y s) (y (s - σ (y s)))) := by
    rw [intervalIntegral.integral_sub ((hx.continuous_field hFc hσc).intervalIntegrable _ _)
      ((hy.continuous_field hFc hσc).intervalIntegrable _ _)]
    simp only [picardOp]
    abel
  have hexp : ∀ s, HasDerivAt (fun s => p * D / m * Real.exp (m * s))
      (p * (D * Real.exp (m * s))) s := by
    intro s
    have h1 : HasDerivAt (fun s => m * s) m s := by simpa using (hasDerivAt_id s).const_mul m
    convert (h1.exp).const_mul (p * D / m) using 1
    field_simp
  have hcI : Continuous fun s => p * (D * Real.exp (m * s)) := by fun_prop
  rw [hsub]
  calc _ ≤ ∫ s in (0 : ℝ)..r, p * (D * Real.exp (m * s)) :=
        intervalIntegral.norm_integral_le_of_norm_le hr0
          (Eventually.of_forall fun s hs => hpt s hs.1.le (hs.2.trans hrT))
          (hcI.intervalIntegrable _ _)
    _ = p * D / m * Real.exp (m * r) - p * D / m * Real.exp (m * 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hexp s)
          (hcI.intervalIntegrable _ _)
    _ ≤ p * D / m * Real.exp (m * r) := by
        have : 0 ≤ p * D / m * Real.exp (m * 0) := by positivity
        linarith
    _ ≤ D / 2 * Real.exp (m * r) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ hm0 two_pos]
        nlinarith

/-- Global existence for the equation `x'(t) = F (x(t)) (x(t - σ(x(t))))` with a state-dependent
delay `σ ≥ 0`, for `F` of linear growth, `F` and `σ` Lipschitz on balls, and a bounded Lipschitz
history `φ`. -/
private theorem exists_delay_solution [CompleteSpace E] (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hσ : ∀ x, 0 ≤ σ x) (hF : ∀ x y, ‖F x y‖ ≤ K * (1 + ‖x‖ + ‖y‖))
    (hFc : Continuous fun p : E × E => F p.1 p.2) (hσc : Continuous σ)
    (hlip : ∀ R, ∃ ℓ, 0 ≤ ℓ ∧ ∀ a b a' b', ‖a‖ ≤ R → ‖b‖ ≤ R → ‖a'‖ ≤ R → ‖b'‖ ≤ R →
      ‖F a b - F a' b'‖ ≤ ℓ * (‖a - a'‖ + ‖b - b'‖) ∧ |σ a - σ a'| ≤ ℓ * ‖a - a'‖)
    (hφB : ∀ t ≤ 0, ‖φ t‖ ≤ B) (hφL : ∀ s ≤ 0, ∀ t ≤ 0, ‖φ t - φ s‖ ≤ L * |t - s|) :
    ∃ x : ℝ → E, Continuous x ∧ (∀ t ≤ 0, x t = φ t) ∧
      (∀ t, ‖x t‖ ≤ (B + 1) * Real.exp (3 * K * max t 0)) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt x (F (x t) (x (t - σ (x t)))) (Ici t) t := by
  set X : ℕ → ℝ → E := fun n => (picardOp F σ φ)^[n] fun t => φ (min t 0) with hX
  have hsucc : ∀ n, X (n + 1) = picardOp F σ φ (X n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hadm : ∀ n, Adm φ K B L (X n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by simp [hX, min_eq_left ht], fun t => ?_, fun T hT s hs t ht => ?_⟩
      · have h1 : 1 ≤ Real.exp (3 * K * max t 0) := Real.one_le_exp (by positivity)
        have h2 := hφB (min t 0) (min_le_right _ _)
        simp only [hX, Function.iterate_zero, id]
        nlinarith
      · have h1 := hφL (min s 0) (min_le_right _ _) (min t 0) (min_le_right _ _)
        have h3 : |min t 0 - min s 0| ≤ |t - s| := by simpa using abs_min_sub_min_le_max t 0 s 0
        simp only [hX, Function.iterate_zero, id]
        have h4 : 0 ≤ 3 * K * ((B + 1) * Real.exp (3 * K * T)) * |t - s| := by positivity
        have h5 : L * |min t 0 - min s 0| ≤ L * |t - s| := by gcongr
        rw [add_mul]
        linarith
    | succ n ih => rw [hsucc]; exact ih.picard hK hB hσ hF hFc hσc hφB hφL hL
  have hgeo : ∀ T, 0 ≤ T → ∃ C, 0 ≤ C ∧ ∀ n, ∀ t ≤ T, ‖X n t - X (n + 1) t‖ ≤ C * (1 / 2) ^ n := by
    intro T hT
    obtain ⟨m, hm, hcon⟩ := picard_contract (φ := φ) hK hB hL hσ hFc hσc hlip hT
    set D₀ := 2 * ((B + 1) * Real.exp (3 * K * T)) with hD₀
    have hrec : ∀ n, ∀ t ≤ T, ‖X n t - X (n + 1) t‖ ≤
        D₀ * (1 / 2) ^ n * Real.exp (m * max t 0) := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have h1 := (hadm 0).bound_le hK hB hT ht
        have h2 := (hadm 1).bound_le hK hB hT ht
        have h3 : 1 ≤ Real.exp (m * max t 0) := Real.one_le_exp (by positivity)
        have h4 : 0 ≤ D₀ := by positivity
        calc _ ≤ ‖X 0 t‖ + ‖X (0 + 1) t‖ := norm_sub_le _ _
          _ ≤ D₀ * 1 := by rw [hD₀]; linarith
          _ ≤ _ := by rw [pow_zero, mul_one]; exact le_mul_of_one_le_right h4 h3
      | succ n ih =>
        intro t ht
        have := hcon _ _ (hadm n) (hadm (n + 1)) _ ih t ht
        rw [← hsucc, ← hsucc] at this
        refine this.trans (le_of_eq ?_)
        rw [pow_succ]
        ring
    refine ⟨D₀ * Real.exp (m * T), by positivity, fun n t ht => (hrec n t ht).trans ?_⟩
    have : max t 0 ≤ T := max_le ht hT
    calc D₀ * (1 / 2) ^ n * Real.exp (m * max t 0) ≤ D₀ * (1 / 2) ^ n * Real.exp (m * T) := by
          gcongr
      _ = _ := by ring
  have hlim : ∀ t, ∃ a, Tendsto (fun n => X n t) atTop (𝓝 a) := by
    intro t
    obtain ⟨C, -, hC⟩ := hgeo (max t 0) (le_max_right _ _)
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) C (by norm_num)
      fun n => ?_)
    rw [dist_eq_norm]
    exact hC n t (le_max_left _ _)
  choose x hx using hlim
  have hadmx : Adm φ K B L x := by
    refine ⟨fun t ht => ?_, fun t => ?_, fun T hT s hs t ht => ?_⟩
    · exact tendsto_nhds_unique (hx t)
        (tendsto_const_nhds.congr fun n => ((hadm n).hist t ht).symm)
    · exact le_of_tendsto (hx t).norm (Eventually.of_forall fun n => (hadm n).bound t)
    · exact le_of_tendsto ((hx t).sub (hx s)).norm
        (Eventually.of_forall fun n => (hadm n).lip T hT s hs t ht)
  have hfix : ∀ t, picardOp F σ φ x t = x t := by
    intro t
    set T := max t 0 with hTdef
    have hT : 0 ≤ T := le_max_right _ _
    obtain ⟨C, hC0, hC⟩ := hgeo T hT
    obtain ⟨m, hm, hcon⟩ := picard_contract (φ := φ) hK hB hL hσ hFc hσc hlip hT
    have hdist : ∀ n, ∀ s ≤ T, ‖X n s - x s‖ ≤ 2 * C * (1 / 2) ^ n := by
      intro n s hs
      have h := dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num)
        (fun n => by rw [dist_eq_norm]; exact hC n s hs) (hx s) n
      rw [dist_eq_norm] at h
      refine h.trans (le_of_eq ?_)
      norm_num
      ring
    have hstep : ∀ n, ‖X (n + 1) t - picardOp F σ φ x t‖ ≤
        2 * C * (1 / 2) ^ n / 2 * Real.exp (m * max t 0) := by
      intro n
      rw [hsucc]
      refine hcon _ _ (hadm n) hadmx _ (fun s hs => (hdist n s hs).trans ?_) t (le_max_left _ _)
      have h3 : 1 ≤ Real.exp (m * max s 0) := Real.one_le_exp (by positivity)
      exact le_mul_of_one_le_right (by positivity) h3
    have h0 : Tendsto (fun n : ℕ => 2 * C * (1 / 2 : ℝ) ^ n / 2 * Real.exp (m * max t 0)) atTop
        (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa using ((this.const_mul (2 * C)).div_const 2).mul_const (Real.exp (m * max t 0))
    have h1 : Tendsto (fun n => X (n + 1) t) atTop (𝓝 (picardOp F σ φ x t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hstep h0)
    exact tendsto_nhds_unique h1 ((hx t).comp (tendsto_add_atTop_nat 1))
  refine ⟨x, hadmx.continuous, hadmx.hist, hadmx.bound, fun t ht => ?_⟩
  have hgc := hadmx.continuous_field hFc hσc
  have hder : HasDerivAt (fun s => φ 0 + ∫ v in (0 : ℝ)..s, F (x v) (x (v - σ (x v))))
      (F (x t) (x (t - σ (x t)))) t :=
    ((hgc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  refine hder.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · have hs0 : 0 ≤ s := ht.trans hs
    rw [← hfix s, picardOp, min_eq_right hs0, max_eq_left hs0]
  · rw [← hfix t, picardOp, min_eq_right ht, max_eq_left ht]

end Existence

end

section

private theorem continuation {ψ B : ℝ → ℝ} (hψ : Continuous ψ) (hB : Continuous B) (h0 : ψ 0 < B 0)
    (hstep : ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → t ≤ T → ψ t ≤ B t) → ψ T < B T) :
    ∀ t, 0 ≤ t → ψ t < B t := by
  by_contra! hcon
  obtain ⟨t₀, ht₀, hbad⟩ := hcon
  set S : Set ℝ := {t | 0 ≤ t ∧ B t ≤ ψ t} with hS
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_id).inter (isClosed_le hB hψ)
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hT := hSc.csInf_mem ⟨t₀, ht₀, hbad⟩ hSb
  set T := sInf S
  have hlt : ∀ t, 0 ≤ t → t < T → ψ t < B t := fun t ht htT => by
    by_contra! h
    exact absurd (csInf_le hSb ⟨ht, h⟩) (not_le.2 htT)
  have hT0 : 0 < T := by
    rcases hT.1.eq_or_lt with h | h
    · rw [← h] at hT; exact absurd hT.2 (not_le.2 h0)
    · exact h
  have hTle : ψ T ≤ B T :=
    ContinuousWithinAt.closure_le (s := Ico 0 T)
      (by rw [closure_Ico hT0.ne]; exact ⟨hT0.le, le_rfl⟩) hψ.continuousWithinAt
      hB.continuousWithinAt fun t ht => (hlt t ht.1 ht.2).le
  refine absurd (hstep T hT.1 fun t ht htT => ?_) (not_lt.2 hT.2)
  rcases htT.eq_or_lt with h | h
  · rw [h]; exact hTle
  · exact (hlt t ht h).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- `A₀` and `A₁` linearize `G` at `(0, 0)`, with an error that is small relative to `‖u‖ + ‖v‖`,
and the delay `σ ≥ 0` is Lipschitz at `0` with `σ(0) = τ`. -/
private structure Lin (A₀ A₁ : V →L[ℂ] V) (τ : ℝ) (G : V → V → V) (σ : V → ℝ) : Prop where
  rem : ∀ κ > 0, ∃ ε > 0, ∀ u v, ‖u‖ ≤ ε → ‖v‖ ≤ ε →
    ‖G u v - A₀ u - A₁ v‖ ≤ κ * (‖u‖ + ‖v‖)
  nonneg : ∀ u, 0 ≤ σ u
  delay : ∃ L, 0 ≤ L ∧ ∃ ε > 0, ∀ u, ‖u‖ ≤ ε → |σ u - τ| ≤ L * ‖u‖

variable {A₀ A₁ : V →L[ℂ] V} {τ : ℝ} {G : V → V → V} {σ : V → ℝ}

omit [CompleteSpace V] in
private theorem Lin.local (hL : Lin A₀ A₁ τ G σ) {k' κ ε₀ : ℝ} (hk' : 0 ≤ k') (hκ : 0 < κ)
    (hε₀ : 0 < ε₀) :
    ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧
      (∀ u v, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖G u v‖ ≤ (‖A₀‖ + ‖A₁‖ + 1) * (‖u‖ + ‖v‖)) ∧
      (∀ u, ‖u‖ ≤ ε → |σ u - τ| ≤ 1) ∧
      ∀ u v w, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖v - w‖ ≤ k' * ε * |σ u - τ| →
        ‖G u v - A₀ u - A₁ w‖ ≤ κ * (‖u‖ + ‖w‖) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hL.rem 1 one_pos
  obtain ⟨ε₂, hε₂, h₂⟩ := hL.rem (κ / 2) (by positivity)
  obtain ⟨L, hL0, ε₃, hε₃, h₃⟩ := hL.delay
  set a := ‖A₀‖ + ‖A₁‖ with ha
  set c := (κ / 2 + a) * (k' * L) with hc
  have hc0 : 0 ≤ c := by positivity
  set ε := min (min ε₀ (min ε₁ ε₂)) (min ε₃ (min (1 / (L + 1)) (κ / (2 * (c + 1))))) with hε
  have hε0 : 0 < ε := by positivity
  have l0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have l3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ε ≤ 1 / (L + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l5 : ε ≤ κ / (2 * (c + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε0, l0, fun u v hu hv => ?_, fun u hu => ?_, fun u v w hu hv hvw => ?_⟩
  · have h := h₁ u v (hu.trans l1) (hv.trans l1)
    have e : G u v = (G u v - A₀ u - A₁ v) + A₀ u + A₁ v := by abel
    rw [e]
    refine norm_add₃_le.trans ?_
    have e1 := A₀.le_opNorm u
    have e2 := A₁.le_opNorm v
    have p1 : 0 ≤ ‖A₁‖ * ‖u‖ := by positivity
    have p2 : 0 ≤ ‖A₀‖ * ‖v‖ := by positivity
    rw [ha]
    nlinarith
  · refine (h₃ u (hu.trans l3)).trans ?_
    calc L * ‖u‖ ≤ (L + 1) * (1 / (L + 1)) := by
          gcongr
          · linarith
          · exact hu.trans l4
      _ = 1 := by field_simp
  · have h := h₂ u v (hu.trans l2) (hv.trans l2)
    have hd := h₃ u (hu.trans l3)
    have hvw' : ‖v - w‖ ≤ k' * ε * (L * ‖u‖) := hvw.trans (by gcongr)
    have hv' : ‖v‖ ≤ ‖w‖ + ‖v - w‖ := by
      calc ‖v‖ = ‖w + (v - w)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hcε : c * ε ≤ κ / 2 := by
      calc c * ε ≤ (c + 1) * (κ / (2 * (c + 1))) := by
            gcongr
            linarith
        _ = κ / 2 := by field_simp
    have e : G u v - A₀ u - A₁ w = (G u v - A₀ u - A₁ v) + A₁ (v - w) := by
      rw [map_sub]; abel
    rw [e]
    have e2 : ‖A₁ (v - w)‖ ≤ a * ‖v - w‖ := by
      refine (A₁.le_opNorm _).trans ?_
      gcongr
      rw [ha]
      linarith [norm_nonneg A₀]
    calc _ ≤ κ / 2 * (‖u‖ + ‖v‖) + a * ‖v - w‖ := (norm_add_le _ _).trans (add_le_add h e2)
      _ ≤ κ / 2 * (‖u‖ + (‖w‖ + ‖v - w‖)) + a * ‖v - w‖ := by gcongr
      _ = κ / 2 * (‖u‖ + ‖w‖) + (κ / 2 + a) * ‖v - w‖ := by ring
      _ ≤ κ / 2 * (‖u‖ + ‖w‖) + (κ / 2 + a) * (k' * ε * (L * ‖u‖)) := by gcongr
      _ = κ / 2 * (‖u‖ + ‖w‖) + c * ε * ‖u‖ := by rw [hc]; ring
      _ ≤ κ / 2 * (‖u‖ + ‖w‖) + κ / 2 * ‖u‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg w]

omit [CompleteSpace V] in
private theorem lip_of_right_deriv {y y' : ℝ → V} (hc : Continuous y) {K T : ℝ}
    (hd : ∀ t < T, HasDerivWithinAt y (y' t) (Ici t) t) (hb : ∀ t < T, ‖y' t‖ ≤ K) {s t : ℝ}
    (hs : s ≤ T) (ht : t ≤ T) : ‖y t - y s‖ ≤ K * |t - s| := by
  have key : ∀ s t, s ≤ t → t ≤ T → ‖y t - y s‖ ≤ K * |t - s| := by
    intro s t hst htT
    rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment hc.continuousOn
      (fun x hx => hd x (hx.2.trans_le htT)) (fun x hx => hb x (hx.2.trans_le htT)) t
      ⟨hst, le_rfl⟩
  rcases le_total s t with h | h
  · exact key s t h ht
  · rw [norm_sub_rev, abs_sub_comm]
    exact key t s h hs

omit [CompleteSpace V] in
private theorem hasDerivWithinAt_shift {Z : ℝ → V} {z' : V} {T t : ℝ}
    (h : HasDerivWithinAt Z z' (Ici (t - T)) (t - T)) :
    HasDerivWithinAt (fun s => Z (s - T)) z' (Ici t) t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => s - T) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const T).hasDerivWithinAt
  have := h.scomp t h1 fun s hs => sub_le_sub_right (mem_Ici.1 hs) T
  rwa [one_smul] at this

omit [CompleteSpace V] in
private theorem hasDerivAt_expc (c t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ => ((Real.exp (c * s) : ℝ) : ℂ) • v)
      ((c : ℂ) • ((Real.exp (c * t) : ℝ) : ℂ) • v) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have := (h1.exp.ofReal_comp).smul_const v
  rw [smul_smul]
  convert this using 2
  push_cast
  ring

omit [CompleteSpace V] in
private theorem lin_exp {v : V} {lam : ℝ}
    (hs : (lam : ℂ) • v = A₀ v + ((Real.exp (-(lam * τ)) : ℝ) : ℂ) • A₁ v) (t : ℝ) :
    (lam : ℂ) • ((Real.exp (lam * t) : ℝ) : ℂ) • v - A₀ (((Real.exp (lam * t) : ℝ) : ℂ) • v) -
      A₁ (((Real.exp (lam * (t - τ)) : ℝ) : ℂ) • v) = 0 := by
  have he : Real.exp (lam * (t - τ)) = Real.exp (lam * t) * Real.exp (-(lam * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [smul_comm, hs, map_smul, map_smul, he, smul_add, Complex.ofReal_mul, smul_smul]
  abel

/-- Linearized instability for `y'(t) = G (y(t)) (y(t - σ(y(t))))`: if `v₀ ≠ 0` is a null vector of
the characteristic operator at a real `lam > γ > 0`, and that operator is bounded below on the line
`Re z = γ`, then every solution with history `ρ e^{lam t} v₀`, `ρ > 0` small, leaves a fixed
ball. -/
private theorem linearized_instability (hτ : 0 ≤ τ) (hL : Lin A₀ A₁ τ G σ) {γ lam C : ℝ}
    (hγ : 0 < γ)
    (hγl : γ < lam) (hC : 0 ≤ C)
    (hres : ∀ ω : ℝ, ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ (γ + ω * Complex.I) v‖) {v₀ : V}
    (hv₀ : v₀ ≠ 0)
    (hchar : (lam : ℂ) • v₀ = A₀ v₀ + ((Real.exp (-(lam * τ)) : ℝ) : ℂ) • A₁ v₀) :
    ∃ ε > 0, ∀ ρ > 0, ρ * ‖v₀‖ ≤ ε → ∀ y : ℝ → V, Continuous y →
      (∀ t ≤ 0, y t = ((Real.exp (lam * t) : ℝ) : ℂ) • ((ρ : ℂ) • v₀)) →
      (∀ t, 0 ≤ t → HasDerivWithinAt y (G (y t) (y (t - σ (y t)))) (Ici t) t) →
      ∃ t, 0 ≤ t ∧ ε ≤ ‖y t‖ := by
  set κ := 1 / (4 * (C + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : 12 * C ^ 2 * κ ^ 2 ≤ 1 := by
    rw [hκ, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    nlinarith
  set k := ‖A₀‖ + ‖A₁‖ + 1 with hk
  have hk0 : 0 ≤ k := by positivity
  have hlam : 0 < lam := hγ.trans hγl
  obtain ⟨ε, hε, -, hG, -, hrem⟩ := hL.local (k' := 2 * k + lam) (by positivity) hκ0 one_pos
  refine ⟨ε, hε, fun ρ hρ hρε y hyc hyh hyd => ?_⟩
  by_contra! hcon
  set v := (ρ : ℂ) • v₀ with hv
  have hvn : ‖v‖ ≤ ε := by
    rwa [hv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hneg : ∀ t ≤ 0, ‖y t‖ ≤ ε * Real.exp (lam * t) := by
    intro t ht
    rw [hyh t ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    gcongr
  have hball : ∀ t, ‖y t‖ ≤ ε := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact (hcon t ht).le
    · refine (hneg t ht).trans (mul_le_of_le_one_right hε.le ?_)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le ht)
  set y' : ℝ → V := fun t => if t < 0 then (lam : ℂ) • y t else G (y t) (y (t - σ (y t))) with hy'
  have hd : ∀ t, HasDerivWithinAt y (y' t) (Ici t) t := by
    intro t
    by_cases ht : t < 0
    · have h := hasDerivAt_expc lam t v
      simp only [hy', ite_eq_left ht]
      rw [hyh t ht.le]
      refine (h.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hyh s (le_of_lt hs)
    · simp only [hy', ite_eq_right ht]
      exact hyd t (not_lt.1 ht)
  have hy'b : ∀ t, ‖y' t‖ ≤ (2 * k + lam) * ε := by
    intro t
    by_cases ht : t < 0
    · simp only [hy', ite_eq_left ht]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have h1 : lam * ‖y t‖ ≤ lam * ε := by gcongr; exact hball t
      have h2 : 0 ≤ 2 * k * ε := by positivity
      linarith
    · simp only [hy', ite_eq_right ht]
      refine (hG _ _ (hball t) (hball _)).trans ?_
      have h1 : k * (‖y t‖ + ‖y (t - σ (y t))‖) ≤ k * (ε + ε) := by
        gcongr <;> exact hball _
      have h2 : 0 ≤ lam * ε := by positivity
      linarith
  have hnl : ∀ t, ‖y' t - A₀ (y t) - A₁ (y (t - τ))‖ ≤ κ * (‖y t‖ + ‖y (t - τ)‖) := by
    intro t
    by_cases ht : t < 0
    · have h0 : y' t - A₀ (y t) - A₁ (y (t - τ)) = 0 := by
        simp only [hy', ite_eq_left ht]
        rw [hyh t ht.le, hyh (t - τ) (by linarith)]
        have hs : (lam : ℂ) • v = A₀ v + ((Real.exp (-(lam * τ)) : ℝ) : ℂ) • A₁ v := by
          rw [hv, smul_comm, hchar, smul_add, map_smul, map_smul, smul_comm (ρ : ℂ)]
        exact lin_exp hs t
      rw [h0, norm_zero]
      positivity
    · simp only [hy', ite_eq_right ht]
      refine hrem _ _ _ (hball t) (hball _) ?_
      have := lip_of_right_deriv hyc (T := t) (fun s _ => hd s) (fun s _ => hy'b s)
        (s := t - τ) (t := t - σ (y t)) (by linarith) (by linarith [hL.nonneg (y t)])
      rwa [show t - σ (y t) - (t - τ) = -(σ (y t) - τ) by ring, abs_neg] at this
  set c := min γ (lam - γ) with hc
  have hc0 : 0 < c := lt_min hγ (by linarith)
  set u : ℝ → V := fun t => ((Real.exp (-γ * t) : ℝ) : ℂ) • y t with hu
  have hun : ∀ t, ‖u t‖ = Real.exp (-γ * t) * ‖y t‖ := by
    intro t
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have huc : Continuous u := by
    have : Continuous fun t : ℝ => ((Real.exp (-γ * t) : ℝ) : ℂ) := by fun_prop
    exact this.smul hyc
  have hubd : ∀ t, ‖u t‖ ≤ ε * Real.exp (-(c * |t|)) := by
    intro t
    rw [hun]
    rcases le_total 0 t with ht | ht
    · calc _ ≤ Real.exp (-γ * t) * ε := by gcongr; exact hball t
        _ ≤ ε * Real.exp (-(c * |t|)) := by
            rw [mul_comm, abs_of_nonneg ht]
            have : c * t ≤ γ * t := by gcongr; exact min_le_left _ _
            gcongr
            linarith
    · calc _ ≤ Real.exp (-γ * t) * (ε * Real.exp (lam * t)) := by gcongr; exact hneg t ht
        _ = ε * Real.exp (-γ * t + lam * t) := by rw [Real.exp_add]; ring
        _ ≤ ε * Real.exp (-(c * |t|)) := by
            rw [abs_of_nonpos ht]
            have : (lam - γ) * t ≤ c * t := mul_le_mul_of_nonpos_right (min_le_right _ _) ht
            gcongr
            linarith
  have hu1 : Integrable u := ((integrable_exp_neg_mul_abs hc0).const_mul _).mono'
    huc.aestronglyMeasurable (Eventually.of_forall hubd)
  have hu2 : MemLp u 2 := ((memLp_exp_neg_mul_abs hc0).const_mul _).mono'
    huc.aestronglyMeasurable (Eventually.of_forall hubd)
  have hud : ∀ t, HasDerivWithinAt u (((Real.exp (-γ * t) : ℝ) : ℂ) • y' t +
      ((Real.exp (-γ * t) * -γ : ℝ) : ℂ) • y t) (Ici t) t := by
    intro t
    have h1 : HasDerivAt (fun s => -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    exact (h1.exp.ofReal_comp.hasDerivWithinAt).smul (hd t)
  have hfin := absorb hγ.le hres hκ1 (g := fun _ => 0) huc hud hu1 hu2
    (integrable_zero _ _ _) MemLp.zero (fun t => ?_) hτ 0
  · have h0 : ‖u 0‖ = 0 := by simpa using hfin
    rw [hun, hyh 0 le_rfl] at h0
    simp only [mul_zero, Real.exp_zero, one_mul, Complex.ofReal_one, one_smul, norm_eq_zero,
      hv, smul_eq_zero, Complex.ofReal_eq_zero] at h0
    exact h0.elim hρ.ne' hv₀
  · have he : Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) =
        ((Real.exp (-γ * t) : ℝ) : ℂ) • A₁ (y (t - τ)) := by
      simp only [hu, map_smul, smul_smul]
      congr 1
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have h1 : ((Real.exp (-γ * t) : ℝ) : ℂ) • y' t + ((Real.exp (-γ * t) * -γ : ℝ) : ℂ) • y t +
        (γ : ℂ) • u t - A₀ (u t) - Complex.exp (-(γ * τ)) • A₁ (u (t - τ)) =
        ((Real.exp (-γ * t) : ℝ) : ℂ) • (y' t - A₀ (y t) - A₁ (y (t - τ))) := by
      rw [he]
      simp only [hu, map_smul, smul_sub, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg]
      rw [mul_neg, neg_smul, mul_comm (γ : ℂ)]
      abel
    rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, zero_add]
    have h2 : Real.exp (-γ * t) * ‖y (t - τ)‖ ≤ ‖u (t - τ)‖ := by
      rw [hun]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hγ.le hτ])) (norm_nonneg _)
    calc _ ≤ Real.exp (-γ * t) * (κ * (‖y t‖ + ‖y (t - τ)‖)) := by gcongr; exact hnl t
      _ = κ * (Real.exp (-γ * t) * ‖y t‖ + Real.exp (-γ * t) * ‖y (t - τ)‖) := by ring
      _ ≤ _ := by rw [← hun]; gcongr

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem exists_good_line {A₀ A₁ : V →L[ℂ] V} {τ : ℝ} (hτ : 0 ≤ τ) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) {z₁ : ℂ} (h1 : h z₁ ≠ 0)
    (hz : ∀ z : ℂ, 0 < z.re → ∀ v, charOp A₀ A₁ τ z v = 0 → v ≠ 0 → h z = 0) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ γ, 0 < γ ∧ γ < lam ∧ ∀ ω : ℝ, ∀ v, charOp A₀ A₁ τ (γ + ω * Complex.I) v = 0 → v = 0 := by
  by_contra! hcon
  choose! ω v hv hv0 using hcon
  set f : ℝ → ℂ := fun γ => (γ : ℂ) + (ω γ : ℂ) * Complex.I with hf
  have hre : ∀ γ, (f γ).re = γ := fun γ => by simp [hf]
  have hinf : (f '' Ioo 0 lam).Infinite :=
    (Ioo_infinite hlam).image fun x _ y _ hxy => by rw [← hre x, ← hre y, hxy]
  have hsub : f '' Ioo 0 lam ⊆ Metric.closedBall 0 (‖A₀‖ + ‖A₁‖) := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hvγ := hv γ hγ.1 hγ.2
    have hn : 0 < ‖v γ‖ := norm_pos_iff.2 (hv0 γ hγ.1 hγ.2)
    have he : ‖Complex.exp (-(f γ * τ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have h2 : 0 ≤ γ * τ := mul_nonneg hγ.1.le hτ
      simpa [hf] using h2
    have h2 : f γ • v γ = A₀ (v γ) + Complex.exp (-(f γ * τ)) • A₁ (v γ) := by
      rw [← sub_eq_zero, ← hvγ, charOp]
      abel
    have h3 : ‖f γ‖ * ‖v γ‖ ≤ (‖A₀‖ + ‖A₁‖) * ‖v γ‖ := by
      have e5 : ‖Complex.exp (-(f γ * τ)) • A₁ (v γ)‖ ≤ ‖A₁‖ * ‖v γ‖ := by
        rw [norm_smul]
        calc _ ≤ 1 * (‖A₁‖ * ‖v γ‖) := by gcongr; exact A₁.le_opNorm _
          _ = _ := one_mul _
      rw [← norm_smul, h2]
      linarith [norm_add_le (A₀ (v γ)) (Complex.exp (-(f γ * τ)) • A₁ (v γ)),
        A₀.le_opNorm (v γ)]
    simpa using le_of_mul_le_mul_right h3 hn
  obtain ⟨z₀, -, hacc⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) hsub
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, h z = 0 := by
    rw [frequently_nhdsWithin_iff]
    refine (accPt_iff_frequently.1 hacc).mono ?_
    rintro z ⟨hne, γ, hγ, rfl⟩
    exact ⟨hz _ (by rw [hre]; exact hγ.1) _ (hv γ hγ.1 hγ.2) (hv0 γ hγ.1 hγ.2), hne⟩
  have hana : AnalyticOnNhd ℂ h univ := fun z _ => hh.analyticAt z
  exact h1 (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z₀) hfreq (mem_univ z₁))

end

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {A₀ A₁ : V →L[ℂ] V} {τ : ℝ} {G : V → V → V} {σ : V → ℝ}

omit [CompleteSpace V] in
/-- A solution whose history is bounded by `δ` is bounded by `2 δ e^{2kT}` up to time `T`, as long
as this is at most the radius `ε` on which the field has linear growth `k`. -/
private theorem short_time {k ε δ T : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hσ : ∀ u, 0 ≤ σ u)
    (hG : ∀ u v, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖G u v‖ ≤ k * (‖u‖ + ‖v‖)) (hT : 0 ≤ T)
    (hδε : 2 * δ * Real.exp (2 * k * T) ≤ ε) {y : ℝ → V} (hyc : Continuous y)
    (hyh : ∀ t ≤ 0, ‖y t‖ ≤ δ)
    (hyd : ∀ t, 0 ≤ t → HasDerivWithinAt y (G (y t) (y (t - σ (y t)))) (Ici t) t) :
    ∀ t ≤ T, ‖y t‖ ≤ 2 * δ * Real.exp (2 * k * T) := by
  set B : ℝ → ℝ := fun t => 2 * δ * Real.exp (2 * k * t) with hB
  have hBm : Monotone B := by
    intro s t hst
    simp only [hB]
    gcongr
  have hB0 : B 0 = 2 * δ := by simp [hB]
  have hBd : ∀ t, HasDerivAt (fun t => B t - δ) (2 * k * B t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * k * s) (2 * k) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * k)
    refine ((h1.exp.const_mul (2 * δ)).sub_const δ).congr_deriv ?_
    simp only [hB]
    ring
  have hψ : Continuous fun t => ‖y (min t T)‖ :=
    (hyc.comp (continuous_id.min continuous_const)).norm
  have main := continuation (B := B) hψ (by simp only [hB]; fun_prop)
    (by
      simp only [min_eq_left hT, hB0]
      linarith [hyh 0 le_rfl]) fun T₁ hT₁ hle => ?_
  · intro t ht
    rcases le_total 0 t with h | h
    · have := main t h
      simp only [min_eq_left ht] at this
      exact this.le.trans (hBm ht)
    · exact (hyh t h).trans (by linarith [hBm hT])
  · set r := min T₁ T with hr
    have hr0 : 0 ≤ r := le_min hT₁ hT
    have hrT : r ≤ T := min_le_right _ _
    have hb : ∀ s, 0 ≤ s → s ≤ r → ∀ s' ≤ s, ‖y s'‖ ≤ B s := by
      intro s hs hsr s' hs'
      rcases le_total 0 s' with h | h
      · have := hle s' h (hs'.trans (hsr.trans (min_le_left _ _)))
        rw [min_eq_left (hs'.trans (hsr.trans hrT))] at this
        exact this.trans (hBm hs')
      · exact (hyh s' h).trans (by linarith [hBm hs])
    have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (f := y) (B := fun t => B t - δ) hyc.continuousOn (fun x hx => hyd x hx.1)
      (by rw [hB0]; linarith [hyh 0 le_rfl]) hBd (fun x hx => ?_)
      (right_mem_Icc.2 hr0)
    · have := hBm (min_le_left T₁ T)
      exact lt_of_le_of_lt hfin (by linarith)
    · have h1 := hb x hx.1 hx.2.le x le_rfl
      have h2 := hb x hx.1 hx.2.le (x - σ (y x)) (by linarith [hσ (y x)])
      have h3 : B x ≤ ε := (hBm (hx.2.le.trans hrT)).trans hδε
      refine (hG _ _ (h1.trans h3) (h2.trans h3)).trans ?_
      calc k * (‖y x‖ + ‖y (x - σ (y x))‖) ≤ k * (B x + B x) := by gcongr
        _ = 2 * k * B x := by ring

/-- Decay up to time `T₁ + (τ + 1)` of a solution that stays in the ball of radius `ε` until then:
it is extended by an exponential to the left and by a solution of the linear equation to the right,
and the estimate of `descent` applies to the extended path. -/
private theorem glue (hτ : 0 ≤ τ) {h κ K Γ' k ε β : ℝ} (hk : k = ‖A₀‖ + ‖A₁‖ + 1) (hκ0 : 0 < κ)
    (hΓ : 0 < Γ')
    (hdes : ∀ (M : ℝ) (y y' : ℝ → V) (Bp Bn : ℝ), 0 ≤ M →
      Continuous y → (∀ t, HasDerivWithinAt y (y' t) (Ici t) t) →
      (∀ t, ‖y' t - A₀ (y t) - A₁ (y (t - τ))‖ ≤
        M * Real.exp (-(Γ' * |t|)) + κ * (‖y t‖ + ‖y (t - τ)‖)) →
      (∀ t, 0 ≤ t → ‖y t‖ ≤ Bp * Real.exp (3 * k * t)) →
      (∀ t ≤ 0, ‖y t‖ ≤ Bn * Real.exp (Γ' * t)) →
      ∀ t, ‖y t‖ ≤ K * M * Real.exp (-(h * t)))
    (hσ : ∀ u, 0 ≤ σ u) (hG : ∀ u v, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖G u v‖ ≤ k * (‖u‖ + ‖v‖))
    (hσ1 : ∀ u, ‖u‖ ≤ ε → |σ u - τ| ≤ 1)
    (hrem : ∀ u v w, ‖u‖ ≤ ε → ‖v‖ ≤ ε → ‖v - w‖ ≤ 2 * k * ε * |σ u - τ| →
        ‖G u v - A₀ u - A₁ w‖ ≤ κ * (‖u‖ + ‖w‖))
    {y : ℝ → V} (hyc : Continuous y)
    (hyd : ∀ t, 0 ≤ t → HasDerivWithinAt y (G (y t) (y (t - σ (y t)))) (Ici t) t)
    (hβ : ∀ t ≤ τ + 1, ‖y t‖ ≤ β) {T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (hy : ∀ t ≤ T₁ + (τ + 1), ‖y t‖ ≤ ε) :
    ‖y (T₁ + (τ + 1))‖ ≤
      K * ((Γ' + κ + 2 * k) * Real.exp (Γ' * τ) * β) * Real.exp (-(h * T₁)) := by
  set T := τ + 1 with hT
  have hT0 : 0 < T := by linarith
  have hk1 : 1 ≤ k := by rw [hk]; linarith [norm_nonneg A₀, norm_nonneg A₁]
  have hk0 : 0 < k := by linarith
  have hA0k : ‖A₀‖ ≤ k := by rw [hk]; linarith [norm_nonneg A₁]
  have hA1k : ‖A₁‖ ≤ k := by rw [hk]; linarith [norm_nonneg A₀]
  have hAk : ‖A₀‖ + ‖A₁‖ ≤ k := by rw [hk]; linarith
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ T le_rfl)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hy T (by linarith))
  set Y := y T with hY
  set W : ℝ → V := fun t =>
    ((Real.exp (Γ' * min t 0) : ℝ) : ℂ) • Y + (y (max t 0 + T) - Y) with hW
  have hWc : Continuous W := by
    have h1 : Continuous fun t : ℝ => ((Real.exp (Γ' * min t 0) : ℝ) : ℂ) := by fun_prop
    have h2 : Continuous fun t : ℝ => y (max t 0 + T) := hyc.comp (by fun_prop)
    exact (h1.smul continuous_const).add (h2.sub continuous_const)
  have hWn : ∀ t ≤ 0, W t = ((Real.exp (Γ' * t) : ℝ) : ℂ) • Y := by
    intro t ht
    simp [hW, min_eq_left ht, max_eq_right ht, hY]
  have hWp : ∀ t, 0 ≤ t → W t = y (t + T) := by
    intro t ht
    simp [hW, min_eq_right ht, max_eq_left ht]
  have hWnn : ∀ t ≤ 0, ‖W t‖ = Real.exp (Γ' * t) * ‖Y‖ := by
    intro t ht
    rw [hWn t ht, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hWb : ∀ t ≤ T₁, ‖W t‖ ≤ ε := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · rw [hWp t h0]; exact hy _ (by linarith)
    · rw [hWnn t h0]
      have h1 : Real.exp (Γ' * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hΓ.le h0)
      calc _ ≤ 1 * ε := by gcongr; exact hy T (by linarith)
        _ = ε := one_mul _
  set W' : ℝ → V := fun t => if t < 0 then (Γ' : ℂ) • W t else
    G (y (t + T)) (y (t + T - σ (y (t + T)))) with hW'
  have hWd : ∀ t, HasDerivWithinAt W (W' t) (Ici t) t := by
    intro t
    by_cases ht : t < 0
    · simp only [hW', ite_eq_left ht]
      rw [hWn t ht.le]
      refine ((hasDerivAt_expc Γ' t Y).congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hWn s (le_of_lt hs)
    · have ht0 : 0 ≤ t := not_lt.1 ht
      simp only [hW', ite_eq_right ht]
      have h1 : HasDerivWithinAt (fun s => y (s - -T))
          (G (y (t + T)) (y (t + T - σ (y (t + T))))) (Ici t) t := by
        refine hasDerivWithinAt_shift ?_
        rw [sub_neg_eq_add]
        exact hyd (t + T) (by linarith)
      simp only [sub_neg_eq_add] at h1
      exact h1.congr (fun s hs => hWp s (ht0.trans hs)) (hWp t ht0)
  have hyder : ∀ s, 0 ≤ s → s ≤ T₁ + T → ‖G (y s) (y (s - σ (y s)))‖ ≤ 2 * k * ε := by
    intro s hs hsT
    refine (hG _ _ (hy s hsT) (hy _ (by linarith [hσ (y s)]))).trans ?_
    calc k * (‖y s‖ + ‖y (s - σ (y s))‖) ≤ k * (ε + ε) := by
          gcongr
          · exact hy s hsT
          · exact hy _ (by linarith [hσ (y s)])
      _ = _ := by ring
  have hWb' : ∀ t < T₁, ‖W' t‖ ≤ 2 * k * ε + Γ' * ε := by
    intro t ht
    by_cases h0 : t < 0
    · simp only [hW', ite_eq_left h0]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΓ.le]
      have h1 : Γ' * ‖W t‖ ≤ Γ' * ε := by gcongr; exact hWb t ht.le
      have h2 : 0 ≤ 2 * k * ε := by positivity
      linarith
    · simp only [hW', ite_eq_right h0]
      have h1 := hyder (t + T) (by linarith [not_lt.1 h0]) (by linarith)
      have h2 : 0 ≤ Γ' * ε := by positivity
      linarith
  have hφL : ∀ s ≤ (0 : ℝ), ∀ t ≤ (0 : ℝ), ‖W (t + T₁) - W (s + T₁)‖ ≤
      (2 * k * ε + Γ' * ε) * |t - s| := by
    intro s hs t ht
    have := lip_of_right_deriv hWc (T := T₁) (fun r _ => hWd r) hWb' (s := s + T₁) (t := t + T₁)
      (by linarith) (by linarith)
    rwa [show t + T₁ - (s + T₁) = t - s by ring] at this
  obtain ⟨x, hxc, hxh, hxb, hxd⟩ := exists_delay_solution (F := fun u v => A₀ u + A₁ v)
    (σ := fun _ => τ) (φ := fun s => W (s + T₁)) (K := k) (B := ε) (L := 2 * k * ε + Γ' * ε)
    hk0.le hε0 (by positivity) (fun _ => hτ)
    (fun u v => by
      have e1 := A₀.le_opNorm u
      have e2 := A₁.le_opNorm v
      have e3 : ‖A₀‖ * ‖u‖ ≤ k * ‖u‖ := by gcongr
      have e4 : ‖A₁‖ * ‖v‖ ≤ k * ‖v‖ := by gcongr
      refine (norm_add_le _ _).trans ?_
      linarith)
    (by fun_prop) continuous_const
    (fun _ => ⟨k, hk0.le, fun a b a' b' _ _ _ _ => ⟨by
      have e1 := A₀.le_opNorm (a - a')
      have e2 := A₁.le_opNorm (b - b')
      have e3 : ‖A₀‖ * ‖a - a'‖ ≤ k * ‖a - a'‖ := by gcongr
      have e4 : ‖A₁‖ * ‖b - b'‖ ≤ k * ‖b - b'‖ := by gcongr
      have e5 : A₀ a + A₁ b - (A₀ a' + A₁ b') = A₀ (a - a') + A₁ (b - b') := by
        rw [map_sub, map_sub]; abel
      rw [e5]
      refine (norm_add_le _ _).trans ?_
      linarith, by simp only [sub_self, abs_zero]; positivity⟩⟩)
    (fun t ht => hWb _ (by linarith)) hφL
  set Z : ℝ → V := fun t => x (t - T₁) with hZ
  have hZW : ∀ t ≤ T₁, Z t = W t := by
    intro t ht
    simp only [hZ]
    rw [hxh _ (by linarith), sub_add_cancel]
  set Z' : ℝ → V := fun t => if t < T₁ then W' t else A₀ (Z t) + A₁ (Z (t - τ)) with hZ'
  have hZd : ∀ t, HasDerivWithinAt Z (Z' t) (Ici t) t := by
    intro t
    by_cases ht : t < T₁
    · simp only [hZ', ite_eq_left ht]
      refine (hWd t).congr_of_eventuallyEq ?_ (hZW t ht.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact hZW s (le_of_lt hs)
    · simp only [hZ', ite_eq_right ht]
      have h1 := hasDerivWithinAt_shift (T := T₁) (t := t)
        (hxd (t - T₁) (by linarith [not_lt.1 ht]))
      simp only [hZ]
      rwa [show t - T₁ - τ = t - τ - T₁ by ring] at h1
  set c := Γ' + κ + 2 * k with hc
  have hc0 : 0 < c := by positivity
  set M := c * Real.exp (Γ' * τ) * β with hM
  have hM0 : 0 ≤ M := by positivity
  have hE1 : 1 ≤ Real.exp (Γ' * τ) := Real.one_le_exp (by positivity)
  have hYβ : ‖Y‖ ≤ β := hβ T le_rfl
  have hineq : ∀ t, ‖Z' t - A₀ (Z t) - A₁ (Z (t - τ))‖ ≤
      M * Real.exp (-(Γ' * |t|)) + κ * (‖Z t‖ + ‖Z (t - τ)‖) := by
    intro t
    by_cases ht : t < T₁
    · simp only [hZ', ite_eq_left ht]
      rw [hZW t ht.le, hZW (t - τ) (by linarith)]
      by_cases h0 : t < 0
      · simp only [hW', ite_eq_left h0]
        have n1 : ‖(Γ' : ℂ) • W t‖ = Γ' * ‖W t‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΓ.le]
        have n2 : ‖A₀ (W t)‖ ≤ ‖A₀‖ * ‖W t‖ := A₀.le_opNorm _
        have n3 : ‖A₁ (W (t - τ))‖ ≤ ‖A₁‖ * ‖W t‖ := by
          refine (A₁.le_opNorm _).trans ?_
          have : ‖W (t - τ)‖ ≤ ‖W t‖ := by
            rw [hWnn t h0.le, hWnn (t - τ) (by linarith)]
            gcongr
            linarith
          gcongr
        have n4 : ‖W t‖ ≤ β * Real.exp (-(Γ' * |t|)) := by
          rw [hWnn t h0.le, abs_of_neg h0, mul_comm]
          simp only [mul_neg, neg_neg]
          gcongr
        have n5 : (Γ' + k) * ‖W t‖ ≤ M * Real.exp (-(Γ' * |t|)) := by
          calc (Γ' + k) * ‖W t‖ ≤ (c * Real.exp (Γ' * τ)) * (β * Real.exp (-(Γ' * |t|))) := by
                gcongr
                have : c * 1 ≤ c * Real.exp (Γ' * τ) := by gcongr
                have : Γ' + k ≤ c := by rw [hc]; linarith
                linarith
            _ = _ := by rw [hM]; ring
        have n6 : 0 ≤ κ * (‖W t‖ + ‖W (t - τ)‖) := by positivity
        have n7 : (‖A₀‖ + ‖A₁‖) * ‖W t‖ ≤ k * ‖W t‖ := by gcongr
        have n8 := norm_sub_le ((Γ' : ℂ) • W t - A₀ (W t)) (A₁ (W (t - τ)))
        have n9 := norm_sub_le ((Γ' : ℂ) • W t) (A₀ (W t))
        linarith
      · have ht0 : 0 ≤ t := not_lt.1 h0
        simp only [hW', ite_eq_right h0]
        rw [hWp t ht0]
        set u := y (t + T) with hu
        set w := y (t + T - τ) with hw
        have hub : ‖u‖ ≤ ε := hy _ (by linarith)
        have hsu := abs_le.1 (hσ1 u hub)
        have hs0 : 0 ≤ t + T - σ u := by linarith
        have hlip : ‖y (t + T - σ u) - w‖ ≤ 2 * k * ε * |σ u - τ| := by
          have hl : ∀ s, 0 ≤ s → ∀ r, s ≤ r → r ≤ T₁ + T → ‖y r - y s‖ ≤ 2 * k * ε * (r - s) := by
            intro s hs r hsr hr
            exact norm_image_sub_le_of_norm_deriv_right_le_segment hyc.continuousOn
              (fun q hq => hyd q (hs.trans hq.1))
              (fun q hq => hyder q (hs.trans hq.1) (hq.2.le.trans hr)) r ⟨hsr, le_rfl⟩
          rcases le_total (σ u) τ with hle | hle
          · have := hl (t + T - τ) (by linarith) (t + T - σ u) (by linarith)
              (by linarith [hσ u])
            rw [abs_of_nonpos (by linarith)]
            convert this using 2
            ring
          · have := hl (t + T - σ u) hs0 (t + T - τ) (by linarith) (by linarith)
            rw [abs_of_nonneg (by linarith), norm_sub_rev]
            convert this using 2
            ring
        have hr := hrem u _ w hub (hy _ (by linarith [hσ u])) hlip
        by_cases h1 : τ ≤ t
        · have hW2 : W (t - τ) = w := by
            rw [hWp _ (by linarith), hw]; congr 1; ring
          rw [hW2]
          have : 0 ≤ M * Real.exp (-(Γ' * |t|)) := by positivity
          linarith
        · have h1' : t < τ := not_le.1 h1
          have e1 : ‖W (t - τ)‖ ≤ β := by
            rw [hWnn _ (by linarith)]
            have : Real.exp (Γ' * (t - τ)) ≤ 1 :=
              Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hΓ.le (by linarith))
            calc _ ≤ 1 * β := by gcongr
              _ = β := one_mul _
          have e2 : ‖w‖ ≤ β := hβ _ (by linarith)
          have e3 : G u (y (t + T - σ u)) - A₀ u - A₁ (W (t - τ)) =
              (G u (y (t + T - σ u)) - A₀ u - A₁ w) + A₁ (w - W (t - τ)) := by
            rw [map_sub]; abel
          have e4 : ‖A₁ (w - W (t - τ))‖ ≤ k * (β + β) := by
            refine (A₁.le_opNorm _).trans ?_
            have : ‖w - W (t - τ)‖ ≤ β + β := (norm_sub_le _ _).trans (add_le_add e2 e1)
            gcongr
          have e5 : (κ + 2 * k) * β ≤ M * Real.exp (-(Γ' * |t|)) := by
            have : 1 ≤ Real.exp (Γ' * τ) * Real.exp (-(Γ' * |t|)) := by
              rw [← Real.exp_add, abs_of_nonneg ht0]
              refine Real.one_le_exp ?_
              nlinarith
            have h3 : (κ + 2 * k) * β ≤ c * β := by gcongr; linarith
            calc (κ + 2 * k) * β ≤ c * β * 1 := by linarith
              _ ≤ c * β * (Real.exp (Γ' * τ) * Real.exp (-(Γ' * |t|))) := by gcongr
              _ = _ := by rw [hM]; ring
          rw [e3]
          have e6 : κ * ‖w‖ ≤ κ * β := by gcongr
          have e7 : 0 ≤ κ * ‖W (t - τ)‖ := by positivity
          have e8 := norm_add_le (G u (y (t + T - σ u)) - A₀ u - A₁ w) (A₁ (w - W (t - τ)))
          linarith
    · simp only [hZ', ite_eq_right ht]
      rw [show A₀ (Z t) + A₁ (Z (t - τ)) - A₀ (Z t) - A₁ (Z (t - τ)) = 0 by abel, norm_zero]
      positivity
  have hfin := hdes M Z Z' (ε + 1) ‖Y‖ hM0 (hxc.comp (by fun_prop)) hZd hineq
    (fun t ht => ?_) (fun t ht => ?_) T₁
  · rwa [hZW T₁ le_rfl, hWp T₁ hT₁] at hfin
  · refine (hxb (t - T₁)).trans ?_
    have : max (t - T₁) 0 ≤ t := max_le (by linarith) ht
    gcongr
  · rw [hZW t (by linarith), hWnn t ht, mul_comm]

/-- Linearized stability for `y'(t) = G (y(t)) (y(t - σ(y(t))))`: if the characteristic operator is
bounded below on the closed right half plane, then solutions with a small history stay small and
tend to `0`. -/
private theorem linearized_stability (hτ : 0 ≤ τ) (hL : Lin A₀ A₁ τ G σ) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ z : ℂ, 0 ≤ z.re → ∀ v : V, ‖v‖ ≤ C * ‖charOp A₀ A₁ τ z v‖) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ > 0, ∀ y : ℝ → V, Continuous y → (∀ t ≤ 0, ‖y t‖ ≤ δ) →
      (∀ t, 0 ≤ t → HasDerivWithinAt y (G (y t) (y (t - σ (y t)))) (Ici t) t) →
      (∀ t, 0 ≤ t → ‖y t‖ ≤ ε₀) ∧ Tendsto y atTop (𝓝 0) := by
  set k := ‖A₀‖ + ‖A₁‖ + 1 with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨h, κ, K, Γ', h0, hκ0, hK, hΓ, hdes⟩ := descent hτ hC hres (3 * k)
  obtain ⟨ε, hε, hεε₀, hG, hσ1, hrem⟩ := hL.local (k' := 2 * k) (by positivity) hκ0 hε₀
  set Q := Real.exp (2 * k * (τ + 1)) with hQ
  set c₁ := (Γ' + κ + 2 * k) * Real.exp (Γ' * τ) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set c := (K * c₁ + 2) * (2 * Q) with hc
  have hc0 : 0 < c := by positivity
  set δ := ε / c with hδ
  have hδ0 : 0 < δ := by positivity
  set β := 2 * δ * Q with hβ
  have hβ0 : 0 < β := by positivity
  have hεβ : ε = (K * c₁ + 2) * β := by
    rw [hβ, hδ, hc]
    have : K * c₁ + 2 ≠ 0 := by positivity
    have : Q ≠ 0 := by positivity
    field_simp
  have hβε : β ≤ ε := by
    rw [hεβ]
    have : 0 ≤ K * c₁ * β := by positivity
    nlinarith
  refine ⟨δ, hδ0, fun y hyc hyh hyd => ?_⟩
  have hs := short_time (T := τ + 1) hk0 hδ0 hL.nonneg hG (by linarith) hβε hyc hyh hyd
  have main := continuation (ψ := fun t => ‖y (t + (τ + 1))‖)
    (B := fun t => ε * Real.exp (-(h * t))) (hyc.comp (by fun_prop)).norm (by fun_prop)
    (by
      have h1 := hs (0 + (τ + 1)) (by linarith)
      have h2 : 0 ≤ K * c₁ * β := by positivity
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
      refine lt_of_le_of_lt h1 ?_
      change β < ε
      rw [hεβ]
      linarith) fun T₁ hT₁ hle => ?_
  · refine ⟨fun t ht => ?_, ?_⟩
    · rcases le_total t (τ + 1) with h1 | h1
      · exact (hs t h1).trans (hβε.trans hεε₀)
      · have := main (t - (τ + 1)) (by linarith)
        simp only [sub_add_cancel] at this
        refine this.le.trans ((mul_le_of_le_one_right hε.le ?_).trans hεε₀)
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0.le (by linarith)))
    · have hlim : Tendsto (fun t => ε * Real.exp (-(h * t))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t => -(h * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h0)
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ε
      have h2 : Tendsto (fun t => y (t + (τ + 1))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
          fun _ => norm_nonneg _) ?_ hlim)
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact (main t ht).le
      have h3 := h2.comp (tendsto_atTop_add_const_right atTop (-(τ + 1)) tendsto_id)
      refine h3.congr fun t => ?_
      change y (t + -(τ + 1) + (τ + 1)) = y t
      rw [neg_add_cancel_right]
  · have hy : ∀ t ≤ T₁ + (τ + 1), ‖y t‖ ≤ ε := by
      intro t ht
      rcases le_total t (τ + 1) with h1 | h1
      · exact (hs t h1).trans hβε
      · have := hle (t - (τ + 1)) (by linarith) (by linarith)
        simp only [sub_add_cancel] at this
        refine this.trans (mul_le_of_le_one_right hε.le ?_)
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0.le (by linarith)))
    have hg := glue hτ hk hκ0 hΓ hdes hL.nonneg hG hσ1 hrem hyc hyd (β := β) hs hT₁ hy
    refine lt_of_le_of_lt hg ?_
    have h2 : K * (c₁ * β) < ε := by rw [hεβ]; linarith
    exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)

end

section

private theorem key_ineq {a D j x w : ℝ} (ha : 0 < a) (hD : 0 < D) (hj : 0 ≤ j) (hx : 0 ≤ x)
    (h1 : a * j ≤ D ^ 2) (h2 : 2 * a ^ 2 * j ≤ D ^ 3) :
    a ^ 2 * (j + D) ^ 2 * ((x + D) ^ 2 + w ^ 2) ≤
      ((x * (j + D) + a * D) ^ 2 + (w * (j + D)) ^ 2) * ((x + D + j) ^ 2 + w ^ 2) := by
  have e1 : 0 ≤ D * (x + D + j) - a * j := by nlinarith [mul_nonneg hD.le hx, mul_nonneg hD.le hj]
  have e2 : 0 ≤ (j + D) ^ 3 - 2 * a ^ 2 * j := by
    have : D ^ 3 ≤ (j + D) ^ 3 := by gcongr; linarith
    linarith
  have key : 0 ≤ x ^ 2 * (j + D) ^ 2 * ((x + D + j) ^ 2 + w ^ 2) +
      2 * x * (j + D) * a * D * w ^ 2 +
      2 * x * (j + D) * a * (x + D + j) * (D * (x + D + j) - a * j) +
      a ^ 2 * j ^ 2 * x * (x + 2 * D + 2 * j) +
      w ^ 2 * (j + D) ^ 2 * (x * (x + 2 * D + 2 * j)) + w ^ 4 * (j + D) ^ 2 +
      w ^ 2 * (j + D) * ((j + D) ^ 3 - 2 * a ^ 2 * j) + a ^ 2 * w ^ 2 * j ^ 2 := by
    have := ha.le
    have := hD.le
    positivity
  nlinarith [key]

/-- The ratio `1 + δ / (z + b)` of all infectious to asymptomatic individuals in a mode of
frequency `z`; at `z = 0` it is `Params.k`. -/
private noncomputable def ratio (b δ : ℝ) (z : ℂ) : ℂ := 1 + δ / (z + b)

private theorem ratio_parts {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ (ratio b δ z).re ∧ (ratio b δ z).re ≤ 1 + δ / b ∧ ‖ratio b δ z‖ ≤ 1 + δ / b ∧
      ∃ s, 0 ≤ s ∧ (ratio b δ z).im = -(s * z.im) := by
  set Q := (z.re + b) ^ 2 + z.im ^ 2 with hQ
  have hzb : 0 < z.re + b := by linarith
  have hQ0 : 0 < Q := by positivity
  have hns : Complex.normSq (z + b) = Q := by
    rw [Complex.normSq_apply]; simp [hQ]; ring
  have hbn : b ≤ ‖z + (b : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simpa using hz
  have hn : ‖(δ : ℂ) / (z + b)‖ ≤ δ / b := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ]
    gcongr
  have hre : (ratio b δ z).re = 1 + δ * (z.re + b) / Q := by
    simp [ratio, Complex.div_re, hns]
  have him : (ratio b δ z).im = -(δ / Q * z.im) := by
    simp [ratio, Complex.div_im, hns]; ring
  refine ⟨?_, ?_, ?_, δ / Q, by positivity, him⟩
  · rw [hre]
    have : 0 ≤ δ * (z.re + b) / Q := by positivity
    linarith
  · have h1 := (Complex.re_le_norm _).trans hn
    simp only [ratio, Complex.add_re, Complex.one_re]
    linarith
  · refine (norm_add_le _ _).trans ?_
    simpa using hn

/-- the reduced characteristic equation has no root in the closed right half plane -/
private theorem reduced_ne {a b δ D j q m τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hj : 0 ≤ j) (hτ : 0 ≤ τ) (hm : 0 ≤ m)
    (H : (q = 0 ∧ m * (1 + δ / b) < a) ∨ (m * (1 + δ / b) = a ∧ 0 < j ∧
      -(q * (1 + δ / b)) * (j + D) < a * j ∧ a * j ≤ D ^ 2 ∧ 2 * a ^ 2 * j ≤ D ^ 3))
    {z : ℂ} (hz : 0 ≤ z.re) :
    z + a + q * ratio b δ z ≠
      m * Complex.exp (-(z * τ)) * ratio b δ z * ((z + D) / (z + j + D)) := by
  intro heq
  obtain ⟨g1, g2, g3, s, hs, g4⟩ := ratio_parts hb hδ hz
  set g := ratio b δ z
  set k := 1 + δ / b with hk
  have he : ‖Complex.exp (-(z * τ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ z.re * τ := mul_nonneg hz hτ
    simpa using this
  set P := (z.re + D + j) ^ 2 + z.im ^ 2 with hP
  have hP0 : 0 < P := by positivity
  have hnum : Complex.normSq (z + D) = (z.re + D) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hden : Complex.normSq (z + j + D) = P := by
    rw [Complex.normSq_apply]; simp [hP]; ring
  have hmk : ‖(m : ℂ) * Complex.exp (-(z * τ)) * g‖ ≤ m * k := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
    calc m * ‖Complex.exp (-(z * τ))‖ * ‖g‖ ≤ m * 1 * k := by gcongr
      _ = m * k := by ring
  have hmk0 : 0 ≤ m * k := (norm_nonneg _).trans hmk
  have hR : Complex.normSq (z + a + q * g) * P ≤ (m * k) ^ 2 * ((z.re + D) ^ 2 + z.im ^ 2) := by
    rw [heq, map_mul Complex.normSq, map_div₀ Complex.normSq, hnum, hden, mul_assoc,
      div_mul_cancel₀ _ hP0.ne', Complex.normSq_eq_norm_sq]
    gcongr
  have hL : Complex.normSq (z + a + q * g) =
      (z.re + a + q * g.re) ^ 2 + (z.im + q * g.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hNP : (z.re + D) ^ 2 + z.im ^ 2 ≤ P := by
    rw [hP]; nlinarith [mul_nonneg hz hj, mul_nonneg hD.le hj]
  rw [hL] at hR
  have hN0 : 0 < (z.re + D) ^ 2 + z.im ^ 2 := by positivity
  rcases H with ⟨hq, hlt⟩ | ⟨hma, hj0, hW, s1, s2⟩
  · have h1 : a ^ 2 ≤ (z.re + a + q * g.re) ^ 2 + (z.im + q * g.im) ^ 2 := by
      rw [hq, zero_mul, zero_mul, add_zero, add_zero]
      have h3 : a ^ 2 ≤ (z.re + a) ^ 2 := by gcongr; linarith
      linarith [sq_nonneg z.im]
    have h2 : (m * k) ^ 2 < a ^ 2 := by gcongr
    refine lt_irrefl (a ^ 2 * ((z.re + D) ^ 2 + z.im ^ 2)) ?_
    calc _ ≤ a ^ 2 * P := mul_le_mul_of_nonneg_left hNP (sq_nonneg a)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP0.le
      _ ≤ _ := hR
      _ < _ := mul_lt_mul_of_pos_right h2 hN0
  · rw [hma] at hR
    rcases le_total 0 q with hq | hq
    · have h1 : a ^ 2 ≤ (z.re + a + q * g.re) ^ 2 + (z.im + q * g.im) ^ 2 := by
        have : 0 ≤ q * g.re := mul_nonneg hq (by linarith)
        have h3 : a ^ 2 ≤ (z.re + a + q * g.re) ^ 2 := by gcongr; linarith
        linarith [sq_nonneg (z.im + q * g.im)]
      have h2 : (z.re + D) ^ 2 + z.im ^ 2 < P := by
        have : (z.re + D) ^ 2 < (z.re + D + j) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
        rw [hP]; linarith
      refine lt_irrefl (a ^ 2 * P) ?_
      calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP0.le
        _ ≤ _ := hR
        _ < _ := mul_lt_mul_of_pos_left h2 (pow_pos ha 2)
    · have hjD : 0 < j + D := by linarith
      have hre : z.re * (j + D) + a * D < (z.re + a + q * g.re) * (j + D) := by
        have h1 : q * k ≤ q * g.re := mul_le_mul_of_nonpos_left g2 hq
        have h2 := mul_le_mul_of_nonneg_right h1 hjD.le
        linarith
      have hre0 : 0 < z.re * (j + D) + a * D := by positivity
      have him : z.im ^ 2 ≤ (z.im + q * g.im) ^ 2 := by
        have h0 : z.im + q * g.im = z.im * (1 + (-q) * s) := by rw [g4]; ring
        rw [h0, mul_pow]
        have h1 : 1 ≤ (1 + (-q) * s) ^ 2 := by
          have : 0 ≤ (-q) * s := mul_nonneg (by linarith) hs
          exact one_le_pow₀ (by linarith)
        exact le_mul_of_one_le_right (sq_nonneg _) h1
      have h3 := key_ineq (w := z.im) ha hD hj hz s1 s2
      have h4 : (z.re * (j + D) + a * D) ^ 2 + (z.im * (j + D)) ^ 2 <
          ((z.re + a + q * g.re) ^ 2 + (z.im + q * g.im) ^ 2) * (j + D) ^ 2 := by
        have h5 : (z.re * (j + D) + a * D) ^ 2 < ((z.re + a + q * g.re) * (j + D)) ^ 2 := by
          gcongr
        have h6 := mul_le_mul_of_nonneg_right him (sq_nonneg (j + D))
        rw [add_mul, ← mul_pow, ← mul_pow]
        rw [← mul_pow, ← mul_pow] at h6
        linarith
      refine lt_irrefl (a ^ 2 * (j + D) ^ 2 * ((z.re + D) ^ 2 + z.im ^ 2)) ?_
      calc _ ≤ _ := h3
        _ < _ := mul_lt_mul_of_pos_right h4 hP0
        _ = ((z.re + a + q * g.re) ^ 2 + (z.im + q * g.im) ^ 2) * P * (j + D) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hR (sq_nonneg (j + D))
        _ = _ := by ring

/-- elimination: a nonzero null vector of the characteristic matrix zeros the reduced factor -/
private theorem eliminate {a b δ D j q m σ e₁ : ℝ} (hb : 0 < b) (hD : 0 < D) (hj : 0 ≤ j)
    (hem : e₁ * σ = m) {z e u₁ u₂ u₃ : ℂ} (hz : 0 ≤ z.re)
    (h1 : z * u₁ = -((j + D) * u₁) - σ * (u₂ + u₃))
    (h2 : z * u₂ = -(q * (u₂ + u₃)) - a * u₂ + e * (e₁ * j * u₁ + m * (u₂ + u₃)))
    (h3 : z * u₃ = δ * u₂ - b * u₃) :
    (u₂ = 0 → u₁ = 0 ∧ u₃ = 0) ∧
      (z + a + q * ratio b δ z - m * e * ratio b δ z * ((z + D) / (z + j + D))) * u₂ = 0 := by
  have hzb : z + b ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hzj : z + j + D ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hu3 : u₃ = δ * u₂ / (z + b) := by
    rw [eq_div_iff hzb]; linear_combination h3
  have hg : u₂ + u₃ = ratio b δ z * u₂ := by rw [hu3, ratio]; ring
  have hu1 : u₁ = -(σ * (u₂ + u₃)) / (z + j + D) := by
    rw [eq_div_iff hzj]; linear_combination h1
  refine ⟨fun h => ?_, ?_⟩
  · have h3' : u₃ = 0 := by rw [hu3, h]; simp
    exact ⟨by rw [hu1, h, h3']; simp, h3'⟩
  · have hem' : (e₁ : ℂ) * σ = m := by exact_mod_cast hem
    rw [hu1, hg] at h2
    rw [← hem'] at h2 ⊢
    have : (z + D) / (z + j + D) = 1 - j / (z + j + D) := by field_simp; ring
    rw [this]
    linear_combination h2

/-- a positive real root when the reduced equation is negative at zero -/
private theorem exists_real_root {a b δ D j q m τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hD : 0 < D)
    (hj : 0 ≤ j) (hτ : 0 ≤ τ) (hm : 0 ≤ m)
    (h0 : a + q * (1 + δ / b) < m * (1 + δ / b) * (D / (j + D))) :
    ∃ lam : ℝ, 0 < lam ∧ lam + a + q * (1 + δ / (lam + b)) =
      m * Real.exp (-(lam * τ)) * (1 + δ / (lam + b)) * ((lam + D) / (lam + j + D)) := by
  set f : ℝ → ℝ := fun x => x + a + q * (1 + δ / (x + b)) -
    m * Real.exp (-(x * τ)) * (1 + δ / (x + b)) * ((x + D) / (x + j + D)) with hf
  set k := 1 + δ / b with hk
  have hk0 : 0 < k := by positivity
  set X := |q| * k + m * k with hX
  have hX0 : 0 ≤ X := by positivity
  have hcont : ContinuousOn f (Icc 0 X) := by
    intro x hx
    have h1 : x + b ≠ 0 := by linarith [hx.1]
    have h2 : x + j + D ≠ 0 := by linarith [hx.1]
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hf]
    fun_prop (disch := assumption)
  have hf0 : f 0 < 0 := by
    simp only [hf]
    simp only [zero_add, zero_mul, neg_zero, Real.exp_zero, mul_one]
    linarith
  have hfX : 0 < f X := by
    have g1 : 1 + δ / (X + b) ≤ k := by
      rw [hk]; gcongr; linarith
    have g0 : 0 < 1 + δ / (X + b) := by positivity
    have h1 : |q * (1 + δ / (X + b))| ≤ |q| * k := by
      rw [abs_mul, abs_of_pos g0]; gcongr
    have h2 : m * Real.exp (-(X * τ)) * (1 + δ / (X + b)) * ((X + D) / (X + j + D)) ≤
        m * 1 * k * 1 := by
      have e1 : Real.exp (-(X * τ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have e2 : (X + D) / (X + j + D) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      gcongr
    have h3 := neg_le_of_abs_le h1
    simp only [hf]
    linarith
  obtain ⟨lam, hl, hfl⟩ := intermediate_value_Icc hX0 hcont ⟨hf0.le, hfX.le⟩
  refine ⟨lam, lt_of_le_of_ne hl.1 fun h => ?_, by simp only [hf] at hfl; linarith⟩
  rw [← h] at hfl
  exact hf0.ne hfl

/-- The characteristic function of the linearized model, multiplied by `(z + b) (z + j + D)`, so
that it is entire. -/
private noncomputable def entire (a b δ D j q m τ : ℝ) (z : ℂ) : ℂ :=
  ((z + a) * (z + b) + q * (z + b + δ)) * (z + j + D) -
    m * Complex.exp (-(z * τ)) * (z + b + δ) * (z + D)

private theorem entire_differentiable (a b δ D j q m τ : ℝ) :
    Differentiable ℂ (entire a b δ D j q m τ) := by
  unfold entire; fun_prop

private theorem entire_eq {a b δ D j q m τ : ℝ} (hb : 0 < b) (hD : 0 < D) (hj : 0 ≤ j) {z : ℂ}
    (hz : 0 ≤ z.re) :
    entire a b δ D j q m τ z = (z + a + q * ratio b δ z -
      m * Complex.exp (-(z * τ)) * ratio b δ z * ((z + D) / (z + j + D))) *
      ((z + b) * (z + j + D)) := by
  have hzb : z + b ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hzj : z + j + D ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold entire ratio
  field_simp

private theorem entire_ne {a b δ D j q m τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hj : 0 ≤ j) (hτ : 0 ≤ τ) (hm : 0 ≤ m) : ∃ z, entire a b δ D j q m τ z ≠ 0 := by
  set k := 1 + δ / b with hk
  have hk0 : 0 < k := by positivity
  set X := |q| * k + m * k with hX
  have hX0 : 0 ≤ X := by positivity
  have hz : 0 ≤ ((X : ℝ) : ℂ).re := by simpa using hX0
  refine ⟨(X : ℂ), ?_⟩
  rw [entire_eq hb hD hj hz]
  obtain ⟨-, -, g3, -⟩ := ratio_parts hb hδ hz
  have hzb : ((X : ℝ) : ℂ) + b ≠ 0 := by
    norm_cast; positivity
  have hzj : ((X : ℝ) : ℂ) + j + D ≠ 0 := by
    norm_cast; positivity
  refine mul_ne_zero (fun h => ?_) (mul_ne_zero hzb hzj)
  have h1 : ((X + a : ℝ) : ℂ) = m * Complex.exp (-(X * τ)) * ratio b δ X *
      ((X + D) / (X + j + D)) - q * ratio b δ X := by push_cast; linear_combination h
  have h2 : ‖((X + a : ℝ) : ℂ)‖ ≤ m * 1 * k * 1 + |q| * k := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have e1 : ‖Complex.exp (-((X : ℂ) * τ))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.2 ?_
        have : 0 ≤ X * τ := by positivity
        simpa using this
      have e2 : ‖((X : ℂ) + D) / (X + j + D)‖ ≤ 1 := by
        have : ((X : ℂ) + D) / (X + j + D) = (((X + D) / (X + j + D) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_le_one (by positivity)]
        linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
      gcongr
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  linarith

end

section

private theorem nonpos_of_outside {u u' : ℝ → ℝ} (hc : Continuous u)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (h0 : u 0 ≤ 0) (hout : ∀ t, 0 ≤ t → 0 < u t → u' t ≤ 0) {T : ℝ} (hT : 0 ≤ T) : u T ≤ 0 := by
  by_contra! h
  set e := u T / (2 * (T + 1)) with he'
  have he : 0 < e := by positivity
  have hcomp := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := T)
    (f := u) (f' := u') (B := fun t => e * (t + 1)) (B' := fun _ => e)
    hc.continuousOn (fun t ht => hd t ht.1)
    (by simpa using h0.trans he.le) (by fun_prop)
    (fun t _ => by simpa using (((hasDerivAt_id t).add_const 1).const_mul e).hasDerivWithinAt)
    (fun t ht heq => (hout t ht.1 (heq ▸ mul_pos he (by linarith [ht.1]))).trans_lt he)
    (x := T) ⟨hT, le_rfl⟩
  have heq : e * (T + 1) = u T / 2 := by rw [he']; field_simp
  linarith

private theorem lip_on_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ ℓ, 0 ≤ ℓ ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ ℓ * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y hx hy => ?_⟩
  exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z) (fun z hz => (hC z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)

/-- truncation of a state to `[0, M] × [0, ∞) × [0, ∞)` (when `0 ≤ M`) -/
private noncomputable def trunc (M : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max 0 (min u.1 M), max 0 u.2.1, max 0 u.2.2)

private theorem trunc_lip (M : ℝ) (u v : ℝ × ℝ × ℝ) : ‖trunc M u - trunc M v‖ ≤ ‖u - v‖ := by
  have h1 : |max 0 (min u.1 M) - max 0 (min v.1 M)| ≤ |u.1 - v.1| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simpa using abs_min_sub_min_le_max u.1 M v.1 M
  have h2 : |max 0 u.2.1 - max 0 v.2.1| ≤ |u.2.1 - v.2.1| := by
    simpa using abs_max_sub_max_le_max 0 u.2.1 0 v.2.1
  have h3 : |max 0 u.2.2 - max 0 v.2.2| ≤ |u.2.2 - v.2.2| := by
    simpa using abs_max_sub_max_le_max 0 u.2.2 0 v.2.2
  simp only [Prod.norm_def, trunc, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le_max h1 (max_le_max h2 h3)

private theorem trunc_zero {M : ℝ} (hM : 0 ≤ M) : trunc M 0 = 0 := by
  simp [trunc, hM]

private theorem trunc_norm {M : ℝ} (hM : 0 ≤ M) (u : ℝ × ℝ × ℝ) : ‖trunc M u‖ ≤ ‖u‖ := by
  simpa [trunc_zero hM] using trunc_lip M u 0

/-- nonlinear part of the vector field -/
private noncomputable def nonlin (p : Params) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (p.piS - p.α * w.1.1 * (w.1.2.1 + w.1.2.2) / p.N,
    p.α * Real.exp (-(p.η * p.τ (w.1.2.1 + w.1.2.2))) * w.2.1 * (w.2.2.1 + w.2.2.2) / p.N,
    p.δ₁ * w.1.2.1)

private theorem nonlin_contDiff (p : Params) (hp : p.Admissible) : ContDiff ℝ 1 (nonlin p) := by
  have := hp.contDiff_τ
  have h1 : ContDiff ℝ 1 fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => p.τ (w.1.2.1 + w.1.2.2) :=
    this.comp (by fun_prop)
  have h2 : ContDiff ℝ 1 fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      Real.exp (-(p.η * p.τ (w.1.2.1 + w.1.2.2))) := (contDiff_const.mul h1).neg.exp
  unfold nonlin
  fun_prop

/-- linear loss terms -/
private noncomputable def loss (p : Params) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.dS * u.1, (p.δ + p.dS) * u.2.1, (p.μ + p.d + p.dS) * u.2.2)

private theorem loss_norm (p : Params) (hp : p.Admissible) (u : ℝ × ℝ × ℝ) :
    ‖loss p u‖ ≤ (p.dS + p.δ + p.μ + p.d) * ‖u‖ := by
  have := hp.dS_pos; have := hp.δ_nonneg; have := hp.μ_nonneg; have := hp.d_nonneg
  have h1 : |u.1| ≤ ‖u‖ := norm_fst_le u
  have h2 : |u.2.1| ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  have h3 : |u.2.2| ≤ ‖u‖ := (norm_snd_le u.2).trans (norm_snd_le u)
  have h0 := norm_nonneg u
  change max |p.dS * u.1| (max |(p.δ + p.dS) * u.2.1| |(p.μ + p.d + p.dS) * u.2.2|) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · rw [abs_mul, abs_of_pos hp.dS_pos]
    exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
  · rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by linarith)
  · rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by linarith)

/-- global solutions from bounded, nonnegative Lipschitz histories (constructed nonnegative) -/
private theorem exists_model_solution (p : Params) (hp : p.Admissible) {φ : ℝ → ℝ × ℝ × ℝ} {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hφB : ∀ t ≤ 0, ‖φ t‖ ≤ B)
    (hφL : ∀ s ≤ 0, ∀ t ≤ 0, ‖φ t - φ s‖ ≤ L * |t - s|)
    (hφ0 : ∀ t ≤ 0, 0 ≤ (φ t).1 ∧ 0 ≤ (φ t).2.1 ∧ 0 ≤ (φ t).2.2) :
    ∃ x : ℝ → ℝ × ℝ × ℝ,
      p.IsSolution (fun t => (x t).1) (fun t => (x t).2.1) (fun t => (x t).2.2) ∧
        ∀ t ≤ 0, x t = φ t := by
  have hπ := hp.piS_pos; have hdS := hp.dS_pos; have hα := hp.α_pos; have hN := hp.N_pos
  have hδ := hp.δ_nonneg; have hδ₁ := hp.δ₁_nonneg; have hμ := hp.μ_nonneg
  have hd := hp.d_nonneg; have hη := hp.η_nonneg
  set M := B + p.piS / p.dS with hM
  have hM0 : 0 ≤ M := by positivity
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun u v => nonlin p (trunc M u, trunc M v) - loss p u with hF
  set σ : ℝ × ℝ × ℝ → ℝ := fun u => p.τ ((trunc M u).2.1 + (trunc M u).2.2) with hσ
  have htc : Continuous (trunc M) := by unfold trunc; fun_prop
  have hτc := Params.continuous_τ hp
  have hexp : ∀ x, Real.exp (-(p.η * p.τ x)) ≤ 1 := fun x =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hη (hp.τ_nonneg x)))
  have htr : ∀ u, 0 ≤ (trunc M u).1 ∧ (trunc M u).1 ≤ M ∧ 0 ≤ (trunc M u).2.1 ∧
      0 ≤ (trunc M u).2.2 := fun u =>
    ⟨le_max_left _ _, max_le hM0 (min_le_right _ _), le_max_left _ _, le_max_left _ _⟩
  have htn : ∀ u, (trunc M u).2.1 ≤ ‖u‖ ∧ (trunc M u).2.2 ≤ ‖u‖ := fun u =>
    ⟨(le_abs_self _).trans (((norm_fst_le _).trans (norm_snd_le _)).trans (trunc_norm hM0 u)),
      (le_abs_self _).trans (((norm_snd_le _).trans (norm_snd_le _)).trans (trunc_norm hM0 u))⟩
  set K₀ := p.piS + 2 * (p.α * M / p.N) + p.δ₁ with hK₀
  set K := K₀ + (p.dS + p.δ + p.μ + p.d) with hK
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hnl : ∀ u v, ‖nonlin p (trunc M u, trunc M v)‖ ≤ K₀ * (1 + ‖u‖ + ‖v‖) := by
    intro u v
    obtain ⟨a1, a2, a3, a4⟩ := htr u
    obtain ⟨b1, b2, b3, b4⟩ := htr v
    obtain ⟨c1, c2⟩ := htn u
    obtain ⟨d1, d2⟩ := htn v
    have hu := norm_nonneg u
    have hv := norm_nonneg v
    have e1 : 0 ≤ p.α * (trunc M u).1 * ((trunc M u).2.1 + (trunc M u).2.2) / p.N := by positivity
    have e2 : p.α * (trunc M u).1 * ((trunc M u).2.1 + (trunc M u).2.2) / p.N ≤
        2 * (p.α * M / p.N) * ‖u‖ := by
      calc _ ≤ p.α * M * (‖u‖ + ‖u‖) / p.N := by gcongr
        _ = _ := by ring
    set Ex := Real.exp (-(p.η * p.τ ((trunc M u).2.1 + (trunc M u).2.2))) with hEx
    have e0 : 0 ≤ Ex := (Real.exp_pos _).le
    have e3 : 0 ≤ p.α * Ex * (trunc M v).1 * ((trunc M v).2.1 + (trunc M v).2.2) / p.N := by
      positivity
    have e4 : p.α * Ex * (trunc M v).1 * ((trunc M v).2.1 + (trunc M v).2.2) / p.N ≤
        2 * (p.α * M / p.N) * ‖v‖ := by
      calc _ ≤ p.α * 1 * M * (‖v‖ + ‖v‖) / p.N := by gcongr; exact hexp _
        _ = _ := by ring
    have e5 : p.δ₁ * (trunc M u).2.1 ≤ p.δ₁ * ‖u‖ := by gcongr
    have e6 : 0 ≤ p.δ₁ * (trunc M u).2.1 := by positivity
    have q0 : 0 ≤ 2 * (p.α * M / p.N) := by positivity
    have q1 := mul_nonneg q0 hu
    have q2 := mul_nonneg q0 hv
    have q3 := mul_nonneg hδ₁ hu
    have q4 := mul_nonneg hδ₁ hv
    have q5 := mul_nonneg hπ.le hu
    have q6 := mul_nonneg hπ.le hv
    have q7 : K₀ * (1 + ‖u‖ + ‖v‖) = p.piS + 2 * (p.α * M / p.N) + p.δ₁ + p.piS * ‖u‖ +
        2 * (p.α * M / p.N) * ‖u‖ + p.δ₁ * ‖u‖ + p.piS * ‖v‖ + 2 * (p.α * M / p.N) * ‖v‖ +
        p.δ₁ * ‖v‖ := by rw [hK₀]; ring
    rw [q7]
    change max |p.piS - p.α * (trunc M u).1 * ((trunc M u).2.1 + (trunc M u).2.2) / p.N|
      (max |p.α * Ex * (trunc M v).1 * ((trunc M v).2.1 + (trunc M v).2.2) / p.N|
        |p.δ₁ * (trunc M u).2.1|) ≤ _
    refine max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩))
  have hFb : ∀ u v, ‖F u v‖ ≤ K * (1 + ‖u‖ + ‖v‖) := by
    intro u v
    have h1 := (norm_sub_le _ _).trans (add_le_add (hnl u v) (loss_norm p hp u))
    refine h1.trans ?_
    have : (p.dS + p.δ + p.μ + p.d) * ‖u‖ ≤ (p.dS + p.δ + p.μ + p.d) * (1 + ‖u‖ + ‖v‖) := by
      gcongr
      linarith [norm_nonneg v]
    rw [hK, add_mul]
    linarith
  have hnc := nonlin_contDiff p hp
  have hlc : Continuous (loss p) := by unfold loss; fun_prop
  have hFc : Continuous fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => F w.1 w.2 :=
    (hnc.continuous.comp ((htc.comp continuous_fst).prodMk (htc.comp continuous_snd))).sub
      (hlc.comp continuous_fst)
  have hσc : Continuous σ := hτc.comp (by fun_prop)
  have hlip : ∀ R, ∃ ℓ, 0 ≤ ℓ ∧ ∀ a b a' b', ‖a‖ ≤ R → ‖b‖ ≤ R → ‖a'‖ ≤ R → ‖b'‖ ≤ R →
      ‖F a b - F a' b'‖ ≤ ℓ * (‖a - a'‖ + ‖b - b'‖) ∧ |σ a - σ a'| ≤ ℓ * ‖a - a'‖ := by
    intro R
    obtain ⟨ℓ₁, h1, hl1⟩ := lip_on_ball hnc R
    have hT : ContDiff ℝ 1 fun u : ℝ × ℝ × ℝ => p.τ (u.2.1 + u.2.2) :=
      hp.contDiff_τ.comp (by fun_prop)
    obtain ⟨ℓ₂, h2, hl2⟩ := lip_on_ball hT R
    set c := p.dS + p.δ + p.μ + p.d with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨ℓ₁ + ℓ₂ + c, by positivity, fun a b a' b' ha hb ha' hb' => ⟨?_, ?_⟩⟩
    · have e1 := hl1 (trunc M a, trunc M b) (trunc M a', trunc M b')
        (max_le ((trunc_norm hM0 a).trans ha) ((trunc_norm hM0 b).trans hb))
        (max_le ((trunc_norm hM0 a').trans ha') ((trunc_norm hM0 b').trans hb'))
      have e2 : ‖((trunc M a, trunc M b) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) -
          (trunc M a', trunc M b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ :=
        max_le ((trunc_lip M a a').trans (by linarith [norm_nonneg (b - b')]))
          ((trunc_lip M b b').trans (by linarith [norm_nonneg (a - a')]))
      have e3 := loss_norm p hp (a - a')
      have e4 : F a b - F a' b' = (nonlin p (trunc M a, trunc M b) -
          nonlin p (trunc M a', trunc M b')) - loss p (a - a') := by
        have : loss p (a - a') = loss p a - loss p a' := by
          simp only [loss, Prod.fst_sub, Prod.snd_sub, mul_sub, Prod.mk_sub_mk]
        rw [this]
        simp only [hF]
        abel
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      have e5 := mul_le_mul_of_nonneg_left e2 h1
      have e6 : 0 ≤ ℓ₂ * (‖a - a'‖ + ‖b - b'‖) := by positivity
      have e7 : 0 ≤ c * ‖b - b'‖ := by positivity
      linarith
    · have e1 := hl2 (trunc M a) (trunc M a') ((trunc_norm hM0 a).trans ha)
        ((trunc_norm hM0 a').trans ha')
      have e5 := mul_le_mul_of_nonneg_left (trunc_lip M a a') h2
      have e6 : 0 ≤ (ℓ₁ + c) * ‖a - a'‖ := by positivity
      rw [Real.norm_eq_abs] at e1
      simp only [hσ]
      linarith
  obtain ⟨x, hxc, hxh, -, hxd⟩ := exists_delay_solution (F := F) (σ := σ) (φ := φ) hK0 hB hL
    (fun u => hp.τ_nonneg _) hFb hFc hσc hlip hφB hφL
  have d1 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (x t).1)
      (F (x t) (x (t - σ (x t)))).1 (Ici t) t := fun t ht => (hxd t ht).fst
  have d2 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (x t).2.1)
      (F (x t) (x (t - σ (x t)))).2.1 (Ici t) t := fun t ht => (hxd t ht).snd.fst
  have d3 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (x t).2.2)
      (F (x t) (x (t - σ (x t)))).2.2 (Ici t) t := fun t ht => (hxd t ht).snd.snd
  have c1 : Continuous fun t => (x t).1 := hxc.fst
  have c2 : Continuous fun t => (x t).2.1 := hxc.snd.fst
  have c3 : Continuous fun t => (x t).2.2 := hxc.snd.snd
  have hb0 : 0 < p.μ + p.d + p.dS := by linarith
  have ha0 : 0 < p.δ + p.dS := by linarith
  have hx0 := hxh 0 le_rfl
  have hφ00 := hφ0 0 le_rfl
  have hφ01 : (φ 0).1 ≤ B := (le_abs_self _).trans ((norm_fst_le _).trans (hφB 0 le_rfl))
  have hnn : ∀ t, 0 ≤ (x t).1 ∧ (x t).1 ≤ M ∧ 0 ≤ (x t).2.1 ∧ 0 ≤ (x t).2.2 := by
    intro t
    rcases le_total t 0 with ht | ht
    · rw [hxh t ht]
      obtain ⟨g1, g2, g3⟩ := hφ0 t ht
      have g4 : (φ t).1 ≤ B := (le_abs_self _).trans ((norm_fst_le _).trans (hφB t ht))
      have : 0 ≤ p.piS / p.dS := by positivity
      exact ⟨g1, by rw [hM]; linarith, g2, g3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine neg_nonpos.1 (nonpos_of_outside c1.neg (fun s hs => (d1 s hs).neg) ?_ ?_ ht)
      · change -(x 0).1 ≤ 0
        rw [hx0]; linarith
      · intro s hs hneg
        have h1 : (x s).1 < 0 := neg_pos.1 hneg
        have h2 : (trunc M (x s)).1 = 0 := max_eq_left ((min_le_left _ _).trans h1.le)
        change -(p.piS - p.α * (trunc M (x s)).1 * _ / p.N - p.dS * (x s).1) ≤ 0
        rw [h2]
        have := mul_pos hdS (neg_pos.2 h1)
        simp only [mul_zero, zero_mul, zero_div]
        linarith
    · refine sub_nonpos.1 (nonpos_of_outside (c1.sub continuous_const)
        (fun s hs => (d1 s hs).sub_const M) ?_ ?_ ht)
      · change (x 0).1 - M ≤ 0
        rw [hx0, hM]
        have : 0 ≤ p.piS / p.dS := by positivity
        linarith
      · intro s hs hpos
        have h1 : M < (x s).1 := sub_pos.1 hpos
        obtain ⟨a1, -, a3, a4⟩ := htr (x s)
        have h2 : 0 ≤ p.α * (trunc M (x s)).1 *
          ((trunc M (x s)).2.1 + (trunc M (x s)).2.2) / p.N := by positivity
        change p.piS - p.α * (trunc M (x s)).1 *
          ((trunc M (x s)).2.1 + (trunc M (x s)).2.2) / p.N - p.dS * (x s).1 ≤ 0
        have h3 : p.dS * M ≤ p.dS * (x s).1 := by gcongr
        have h4 : p.dS * M = p.dS * B + p.piS := by rw [hM]; field_simp
        have h5 : 0 ≤ p.dS * B := by positivity
        linarith
    · refine neg_nonpos.1 (nonpos_of_outside c2.neg (fun s hs => (d2 s hs).neg) ?_ ?_ ht)
      · change -(x 0).2.1 ≤ 0
        rw [hx0]; linarith
      · intro s hs hneg
        have h1 : (x s).2.1 < 0 := neg_pos.1 hneg
        set v := x (s - σ (x s)) with hv
        obtain ⟨a1, -, a3, a4⟩ := htr v
        have h2 : 0 ≤ p.α * Real.exp (-(p.η * p.τ ((trunc M (x s)).2.1 + (trunc M (x s)).2.2))) *
          (trunc M v).1 * ((trunc M v).2.1 + (trunc M v).2.2) / p.N := by positivity
        change -(p.α * Real.exp (-(p.η * p.τ ((trunc M (x s)).2.1 + (trunc M (x s)).2.2))) *
          (trunc M v).1 * ((trunc M v).2.1 + (trunc M v).2.2) / p.N - (p.δ + p.dS) * (x s).2.1) ≤ 0
        have := mul_pos ha0 (neg_pos.2 h1)
        linarith
    · refine neg_nonpos.1 (nonpos_of_outside c3.neg (fun s hs => (d3 s hs).neg) ?_ ?_ ht)
      · change -(x 0).2.2 ≤ 0
        rw [hx0]; linarith
      · intro s hs hneg
        have h1 : (x s).2.2 < 0 := neg_pos.1 hneg
        have h2 : 0 ≤ p.δ₁ * (trunc M (x s)).2.1 := mul_nonneg hδ₁ (htr (x s)).2.2.1
        change -(p.δ₁ * (trunc M (x s)).2.1 - (p.μ + p.d + p.dS) * (x s).2.2) ≤ 0
        have := mul_pos hb0 (neg_pos.2 h1)
        linarith
  have hid : ∀ t, trunc M (x t) = x t := by
    intro t
    obtain ⟨g1, g2, g3, g4⟩ := hnn t
    simp only [trunc, min_eq_left g2, max_eq_right g1, max_eq_right g3, max_eq_right g4]
  have hσx : ∀ t, σ (x t) = p.τ ((x t).2.1 + (x t).2.2) := fun t => by simp only [hσ, hid]
  refine ⟨x, ⟨c1, c2, c3, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, hxh⟩
  · have := d1 t ht
    simp only [hF, hid] at this
    exact this
  · have := d2 t ht
    simp only [hF, hid, hσx] at this
    exact this
  · have := d3 t ht
    simp only [hF, hid] at this
    exact this

end

section

/-- complexified state space -/
private abbrev V3 := EuclideanSpace ℂ (Fin 3)

private theorem norm_v3 (x y z : ℂ) : ‖(!₂[x, y, z] : V3)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ _
  have h1 := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have h2 := mul_nonneg (norm_nonneg x) (norm_nonneg z)
  have h3 := mul_nonneg (norm_nonneg y) (norm_nonneg z)
  nlinarith

private theorem v3_ext {u v : V3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- instantaneous part of the linearization -/
private noncomputable def opA (a b δ D j q s : ℝ) : V3 →L[ℂ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[-(((j : ℂ) + D) * u 0) - s * (u 1 + u 2),
        -((q : ℂ) * (u 1 + u 2)) - a * u 1, (δ : ℂ) * u 1 - b * u 2]
      map_add' := fun u v => by
        refine v3_ext ?_ ?_ ?_ <;> simp <;> ring
      map_smul' := fun r u => by
        refine v3_ext ?_ ?_ ?_ <;> simp <;> ring }

/-- delayed part of the linearization -/
private noncomputable def opB (e₁ j m : ℝ) : V3 →L[ℂ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[0, (e₁ : ℂ) * j * v 0 + m * (v 1 + v 2), 0]
      map_add' := fun u v => by
        refine v3_ext (by simp) ?_ (by simp)
        simp
        ring
      map_smul' := fun r u => by
        refine v3_ext (by simp) ?_ (by simp)
        simp
        ring }

private theorem opA_apply (a b δ D j q s : ℝ) (u : V3) : opA a b δ D j q s u =
    !₂[-(((j : ℂ) + D) * u 0) - s * (u 1 + u 2),
        -((q : ℂ) * (u 1 + u 2)) - a * u 1, (δ : ℂ) * u 1 - b * u 2] := rfl

private theorem opB_apply (e₁ j m : ℝ) (v : V3) : opB e₁ j m v =
    !₂[0, (e₁ : ℂ) * j * v 0 + m * (v 1 + v 2), 0] := rfl

/-- embedding of real states -/
private noncomputable def emb (x y z : ℝ) : V3 := !₂[(x : ℂ), (y : ℂ), (z : ℂ)]

private theorem emb_eq (x y z : ℝ) : emb x y z = x • emb 1 0 0 + y • emb 0 1 0 + z • emb 0 0 1 := by
  refine v3_ext ?_ ?_ ?_ <;> simp [emb]

private theorem emb_deriv {f g h : ℝ → ℝ} {f' g' h' t : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f f' s t)
    (hg : HasDerivWithinAt g g' s t) (hh : HasDerivWithinAt h h' s t) :
    HasDerivWithinAt (fun t => emb (f t) (g t) (h t)) (emb f' g' h') s t := by
  simp_rw [emb_eq (f _), emb_eq f']
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private theorem emb_continuous {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => emb (f t) (g t) (h t) := by
  simp_rw [emb_eq (f _)]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add
    (hh.smul continuous_const)

private theorem emb_norm_le (x y z : ℝ) : ‖emb x y z‖ ≤ |x| + |y| + |z| := by
  simpa [emb, Complex.norm_real] using norm_v3 (x : ℂ) y z

private theorem le_emb_norm (x y z : ℝ) : max |x| (max |y| |z|) ≤ ‖emb x y z‖ := by
  refine max_le ?_ (max_le ?_ ?_)
  · simpa [emb] using PiLp.norm_apply_le (emb x y z) 0
  · simpa [emb] using PiLp.norm_apply_le (emb x y z) 1
  · simpa [emb] using PiLp.norm_apply_le (emb x y z) 2

/-- The remainder of the inflow into the asymptomatic class after its linear part is removed. -/
private noncomputable def rem2 (c S J q E : ℝ) (φ : ℝ → ℝ) (r y₁ y₂ : ℝ) : ℝ :=
  c * φ r * (S + y₁) * (J + y₂) - c * E * S * J + q * r - (E * (c * J) * y₁ + E * (c * S) * y₂)

/-- survival factor near an equilibrium -/
private noncomputable def surv (p : Params) (J r : ℝ) : ℝ := Real.exp (-(p.η * p.τ (J + r)))

/-- the delay feedback coefficient -/
private noncomputable def qq (p : Params) (S J : ℝ) : ℝ :=
  p.η * deriv p.τ J * (p.α / p.N * surv p J 0 * S * J)

/-- instantaneous linearization at an equilibrium -/
private noncomputable def linA (p : Params) (S J : ℝ) : V3 →L[ℂ] V3 :=
  opA (p.δ + p.dS) (p.μ + p.d + p.dS) p.δ₁ p.dS (p.α / p.N * J) (qq p S J) (p.α / p.N * S)

/-- delayed linearization at an equilibrium -/
private noncomputable def linB (p : Params) (S J : ℝ) : V3 →L[ℂ] V3 :=
  opB (surv p J 0) (p.α / p.N * J) (surv p J 0 * (p.α / p.N * S))

/-- the vector field in coordinates centred at the equilibrium -/
private noncomputable def field (p : Params) (S J : ℝ) (u v : V3) : V3 :=
  linA p S J u + linB p S J v +
    emb (-(p.α / p.N * (u 0).re * ((u 1).re + (u 2).re)))
      (rem2 (p.α / p.N) S J (qq p S J) (surv p J 0) (surv p J) ((u 1).re + (u 2).re) (v 0).re
        ((v 1).re + (v 2).re)) 0

/-- the delay in coordinates centred at the equilibrium -/
private noncomputable def lag (p : Params) (J : ℝ) (u : V3) : ℝ := p.τ (J + ((u 1).re + (u 2).re))

private theorem field_emb {p : Params} {S A I : ℝ} (hE : p.IsEquilibrium S A I)
    (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    field p S (A + I) (emb x₁ x₂ x₃) (emb y₁ y₂ y₃) =
      emb (p.piS - p.α * (S + x₁) * ((A + x₂) + (I + x₃)) / p.N - p.dS * (S + x₁))
        (p.α * Real.exp (-(p.η * p.τ ((A + x₂) + (I + x₃)))) * (S + y₁) *
          ((A + y₂) + (I + y₃)) / p.N - (p.δ + p.dS) * (A + x₂))
        (p.δ₁ * (A + x₂) - (p.μ + p.d + p.dS) * (I + x₃)) := by
  obtain ⟨h1, h2, h3⟩ := hE
  have hs0 : surv p (A + I) 0 = Real.exp (-(p.η * p.τ (A + I))) := by simp [surv]
  have hs : surv p (A + I) (x₂ + x₃) = Real.exp (-(p.η * p.τ ((A + x₂) + (I + x₃)))) := by
    rw [surv]; congr 4; ring
  rw [← hs0] at h2
  rw [← hs]
  have r0 : -((p.α / p.N * (A + I) + p.dS) * x₁) - p.α / p.N * S * (x₂ + x₃) + 0 +
      -(p.α / p.N * x₁ * (x₂ + x₃)) =
      p.piS - p.α * (S + x₁) * ((A + x₂) + (I + x₃)) / p.N - p.dS * (S + x₁) := by
    linear_combination -h1
  have r1 : -(qq p S (A + I) * (x₂ + x₃)) - (p.δ + p.dS) * x₂ +
      (surv p (A + I) 0 * (p.α / p.N * (A + I)) * y₁ +
        surv p (A + I) 0 * (p.α / p.N * S) * (y₂ + y₃)) +
      rem2 (p.α / p.N) S (A + I) (qq p S (A + I)) (surv p (A + I) 0) (surv p (A + I)) (x₂ + x₃)
        y₁ (y₂ + y₃) =
      p.α * surv p (A + I) (x₂ + x₃) * (S + y₁) *
          ((A + y₂) + (I + y₃)) / p.N - (p.δ + p.dS) * (A + x₂) := by
    unfold rem2
    linear_combination -h2
  have r2 : p.δ₁ * x₂ - (p.μ + p.d + p.dS) * x₃ + 0 + 0 =
      p.δ₁ * (A + x₂) - (p.μ + p.d + p.dS) * (I + x₃) := by
    linear_combination -h3
  rw [← r0, ← r1, ← r2]
  refine v3_ext ?_ ?_ ?_
  · simp [field, linA, linB, opA_apply, opB_apply, emb]
  · simp [field, linA, linB, opA_apply, opB_apply, emb]
  · simp [field, linA, linB, opA_apply, opB_apply, emb]

private theorem deriv_remainder {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ ε > 0, ∀ r, |r| ≤ ε → |f (x + r) - f x - r * f'| ≤ κ * |r| := by
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def hκ
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, by positivity, fun r hr => ?_⟩
  have := h2 (y := r) (by rw [Real.dist_eq, sub_zero]; linarith)
  simpa using this

private theorem surv_hasDerivAt {p : Params} (hp : p.Admissible) (J : ℝ) :
    HasDerivAt (surv p J) (-(p.η * deriv p.τ J * surv p J 0)) 0 := by
  have h1 : HasDerivAt (fun r => p.τ (J + r)) (deriv p.τ J) 0 := by
    have h2 := ((Params.differentiable_τ hp) (J + 0)).hasDerivAt
    have := h2.comp_const_add J 0
    rwa [add_zero] at this
  refine ((h1.const_mul p.η).neg.exp).congr_deriv ?_
  change Real.exp (-(p.η * p.τ (J + 0))) * -(p.η * deriv p.τ J) =
    -(p.η * deriv p.τ J * Real.exp (-(p.η * p.τ (J + 0))))
  ring

private theorem rem2_bound {c S J E d : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ} (hφ0 : φ 0 = E)
    (hφ1 : ∀ r, 0 ≤ φ r ∧ φ r ≤ 1) (hd : HasDerivAt φ (-(d * E)) 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ a b r y₁ y₂, a ≤ ε → b ≤ ε → |r| ≤ 2 * a → |y₁| ≤ b → |y₂| ≤ 2 * b →
      |rem2 c S J (d * (c * E * S * J)) E φ r y₁ y₂| ≤ κ * (a + b) := by
  set P := c * (|S| * |J|) with hP
  have hP0 : 0 ≤ P := by positivity
  set κ₁ := min 1 (κ / (4 * (P + 1))) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  obtain ⟨ε₁, hε₁, h1⟩ := deriv_remainder hd hκ₁0
  set Λ := c * ((|d * E| + 1) * 2 * (|J| + 2 * |S|)) + 2 * c with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  refine ⟨min (ε₁ / 2) (κ / (2 * (Λ + 1))), by positivity,
    fun a b r y₁ y₂ ha hb hr hy₁ hy₂ => ?_⟩
  have ha0 : 0 ≤ a := by linarith [abs_nonneg r]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hy₁
  have hr1 : |r| ≤ ε₁ := by linarith [min_le_left (ε₁ / 2) (κ / (2 * (Λ + 1)))]
  have h2 := h1 r hr1
  rw [zero_add, hφ0] at h2
  have h3 : |φ r - E| ≤ (|d * E| + 1) * (2 * a) := by
    have e1 : φ r - E = (φ r - E - r * -(d * E)) + r * -(d * E) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul r, abs_neg]
    have e2 : κ₁ * |r| ≤ 1 * |r| := by gcongr; exact min_le_left _ _
    have e3 : (|d * E| + 1) * |r| ≤ (|d * E| + 1) * (2 * a) := by gcongr
    linarith
  have hκP : P * κ₁ ≤ κ / 4 := by
    have e1 : κ₁ ≤ κ / (4 * (P + 1)) := min_le_right _ _
    calc P * κ₁ ≤ (P + 1) * (κ / (4 * (P + 1))) := by gcongr; linarith
      _ = κ / 4 := by field_simp
  have hbΛ : Λ * b ≤ κ / 2 := by
    have e1 : b ≤ κ / (2 * (Λ + 1)) := hb.trans (min_le_right _ _)
    calc Λ * b ≤ (Λ + 1) * (κ / (2 * (Λ + 1))) := by gcongr; linarith
      _ = κ / 2 := by field_simp
  have haΛ : Λ * a ≤ κ / 2 := by
    have e1 : a ≤ κ / (2 * (Λ + 1)) := ha.trans (min_le_right _ _)
    calc Λ * a ≤ (Λ + 1) * (κ / (2 * (Λ + 1))) := by gcongr; linarith
      _ = κ / 2 := by field_simp
  have hdec : rem2 c S J (d * (c * E * S * J)) E φ r y₁ y₂ =
      c * (S * J) * (φ r - E - r * -(d * E)) + c * ((φ r - E) * (J * y₁ + S * y₂)) +
        c * (φ r * (y₁ * y₂)) := by
    unfold rem2; ring
  have t1 : |c * (S * J) * (φ r - E - r * -(d * E))| ≤ κ / 2 * a := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
    calc _ ≤ P * (κ₁ * (2 * a)) := by
          rw [hP]
          gcongr
          exact h2.trans (by gcongr)
      _ = P * κ₁ * (2 * a) := by ring
      _ ≤ κ / 4 * (2 * a) := by gcongr
      _ = _ := by ring
  have t2 : |c * ((φ r - E) * (J * y₁ + S * y₂))| ≤
      c * ((|d * E| + 1) * 2 * (|J| + 2 * |S|)) * a * b := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    have e1 : |J * y₁ + S * y₂| ≤ (|J| + 2 * |S|) * b := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have : |J| * |y₁| ≤ |J| * b := by gcongr
      have : |S| * |y₂| ≤ |S| * (2 * b) := by gcongr
      linarith
    calc _ ≤ c * ((|d * E| + 1) * (2 * a) * ((|J| + 2 * |S|) * b)) := by gcongr
      _ = _ := by ring
  have t3 : |c * (φ r * (y₁ * y₂))| ≤ 2 * c * b * b := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (hφ1 r).1]
    calc _ ≤ c * (1 * (b * (2 * b))) := by gcongr; exact (hφ1 r).2
      _ = _ := by ring
  rw [hdec]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    t3).trans ?_)
  have s1 : c * ((|d * E| + 1) * 2 * (|J| + 2 * |S|)) * a * b ≤ Λ * a * b := by
    gcongr
    rw [hΛ]; linarith
  have s2 : 2 * c * b * b ≤ Λ * b * b := by
    gcongr
    rw [hΛ]
    have : 0 ≤ c * ((|d * E| + 1) * 2 * (|J| + 2 * |S|)) := by positivity
    linarith
  have s3 : Λ * a * b ≤ κ / 2 * b := by gcongr
  have s4 : Λ * b * b ≤ κ / 2 * b := by gcongr
  nlinarith [mul_nonneg hκ.le ha0]

private theorem re_apply_le (u : V3) (i : Fin 3) : |(u i).re| ≤ ‖u‖ :=
  (Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le u i)

private theorem re_add_le (u : V3) : |(u 1).re + (u 2).re| ≤ 2 * ‖u‖ := by
  refine (abs_add_le _ _).trans ?_
  linarith [re_apply_le u 1, re_apply_le u 2]

private theorem model_lin {p : Params} (hp : p.Admissible) (S J : ℝ) :
    Lin (linA p S J) (linB p S J) (p.τ J) (field p S J) (lag p J) := by
  have hc : 0 ≤ p.α / p.N := (div_pos hp.α_pos hp.N_pos).le
  refine ⟨fun κ hκ => ?_, fun u => hp.τ_nonneg _, ?_⟩
  · obtain ⟨ε, hε, h⟩ := rem2_bound (S := S) (J := J) (d := p.η * deriv p.τ J) hc
      (φ := surv p J) rfl (fun r => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hp.η_nonneg (hp.τ_nonneg _)))⟩) (surv_hasDerivAt hp J)
      (half_pos hκ)
    set c := p.α / p.N with hcdef
    refine ⟨min ε (κ / (4 * (c + 1))), by positivity, fun u v hu hv => ?_⟩
    have h1 := h ‖u‖ ‖v‖ ((u 1).re + (u 2).re) (v 0).re ((v 1).re + (v 2).re)
      (hu.trans (min_le_left _ _)) (hv.trans (min_le_left _ _)) (re_add_le u) (re_apply_le v 0)
      (re_add_le v)
    have e : field p S J u v - linA p S J u - linB p S J v =
      emb (-(c * (u 0).re * ((u 1).re + (u 2).re)))
        (rem2 c S J (qq p S J) (surv p J 0) (surv p J) ((u 1).re + (u 2).re) (v 0).re
        ((v 1).re + (v 2).re)) 0 := by
      unfold field; abel
    rw [e]
    refine (emb_norm_le _ _ _).trans ?_
    have h2 : |-(c * (u 0).re * ((u 1).re + (u 2).re))| ≤ κ / 2 * ‖u‖ := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hc]
      have h3 : ‖u‖ ≤ κ / (4 * (c + 1)) := hu.trans (min_le_right _ _)
      calc _ ≤ c * ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · exact re_apply_le u 0
            · exact re_add_le u
        _ ≤ (c + 1) * (κ / (4 * (c + 1))) * (2 * ‖u‖) := by gcongr; linarith
        _ = _ := by field_simp; ring
    rw [abs_zero]
    have h4 : 0 ≤ κ / 2 * ‖v‖ := by positivity
    change |rem2 c S J (qq p S J) _ _ _ _ _| ≤ _ at h1
    linarith
  · obtain ⟨ε, hε, h⟩ := deriv_remainder ((Params.differentiable_τ hp) J).hasDerivAt one_pos
    refine ⟨2 * (|deriv p.τ J| + 1), by positivity, ε / 2, by positivity, fun u hu => ?_⟩
    have h1 := re_add_le u
    have h2 := h ((u 1).re + (u 2).re) (by linarith)
    unfold lag
    set r := (u 1).re + (u 2).re
    have e1 : p.τ (J + r) - p.τ J = (p.τ (J + r) - p.τ J - r * deriv p.τ J) + r * deriv p.τ J := by
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ (|deriv p.τ J| + 1) * |r| := by linarith
      _ ≤ (|deriv p.τ J| + 1) * (2 * ‖u‖) := by gcongr
      _ = _ := by ring

private theorem model_deriv {p : Params} {S A I : ℝ} (hE : p.IsEquilibrium S A I)
    {x : ℝ → ℝ × ℝ × ℝ}
    (hx : p.IsSolution (fun t => (x t).1) (fun t => (x t).2.1) (fun t => (x t).2.2)) :
    Continuous (fun t => emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I)) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I))
      (field p S (A + I) (emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I))
        ((fun t => emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I))
          (t - lag p (A + I) (emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I))))) (Ici t) t := by
  refine ⟨emb_continuous (hx.continuous_S.sub continuous_const)
    (hx.continuous_A.sub continuous_const) (hx.continuous_I.sub continuous_const), fun t ht => ?_⟩
  have h := emb_deriv ((hx.hasDerivWithinAt_S t ht).sub_const S)
    ((hx.hasDerivWithinAt_A t ht).sub_const A) ((hx.hasDerivWithinAt_I t ht).sub_const I)
  have hl : lag p (A + I) (emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I)) =
      p.τ ((x t).2.1 + (x t).2.2) := by
    unfold lag emb
    simp
    congr 1
    ring
  rw [hl]
  simp only [field_emb hE, add_sub_cancel]
  exact h

private theorem dist_state (x : ℝ × ℝ × ℝ) (S A I : ℝ) :
    dist x (S, A, I) = max |x.1 - S| (max |x.2.1 - A| |x.2.2 - I|) := by
  simp [Prod.dist_eq, Real.dist_eq]

private theorem dist_le_emb (x : ℝ × ℝ × ℝ) (S A I : ℝ) :
    dist x (S, A, I) ≤ ‖emb (x.1 - S) (x.2.1 - A) (x.2.2 - I)‖ := by
  rw [dist_state]; exact le_emb_norm _ _ _

private theorem emb_le_dist (x : ℝ × ℝ × ℝ) (S A I : ℝ) :
    ‖emb (x.1 - S) (x.2.1 - A) (x.2.2 - I)‖ ≤ 3 * dist x (S, A, I) := by
  rw [dist_state]
  refine (emb_norm_le _ _ _).trans ?_
  have h1 := le_max_left |x.1 - S| (max |x.2.1 - A| |x.2.2 - I|)
  have h2 := (le_max_left |x.2.1 - A| |x.2.2 - I|).trans (le_max_right |x.1 - S| _)
  have h3 := (le_max_right |x.2.1 - A| |x.2.2 - I|).trans (le_max_right |x.1 - S| _)
  linarith

private theorem stable_of_roots {p : Params} (hp : p.Admissible) {S A I : ℝ}
    (hE : p.IsEquilibrium S A I)
    (hroot : ∀ z : ℂ, 0 ≤ z.re → ∀ v,
      charOp (linA p S (A + I)) (linB p S (A + I)) (p.τ (A + I)) z v = 0 → v = 0) :
    p.IsLocallyAsymptoticallyStable S A I := by
  have hτ := hp.τ_nonneg (A + I)
  obtain ⟨C, hC, hres⟩ := exists_resolvent_bound hτ (Z := {z : ℂ | 0 ≤ z.re})
    (isClosed_le continuous_const Complex.continuous_re) (fun _ hz => hz) hroot
  have hlin := model_lin hp S (A + I)
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := linearized_stability hτ hlin hC hres (half_pos hε)
    refine ⟨δ / 3, by positivity, fun x hx hist t ht => ?_⟩
    obtain ⟨hc, hd⟩ := model_deriv hE hx
    have := (h _ hc (fun s hs => (emb_le_dist _ _ _ _).trans (by linarith [hist s hs])) hd).1 t ht
    linarith [dist_le_emb (x t) S A I]
  · obtain ⟨δ, hδ, h⟩ := linearized_stability hτ hlin hC hres one_pos
    refine ⟨δ / 3, by positivity, fun x hx hist => ?_⟩
    obtain ⟨hc, hd⟩ := model_deriv hE hx
    have := (h _ hc (fun s hs => (emb_le_dist _ _ _ _).trans (by linarith [hist s hs])) hd).2
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun t => dist_le_emb (x t) S A I)
      (tendsto_zero_iff_norm_tendsto_zero.1 this)

end

section

private theorem endemic_slope_near_threshold (p : Params) (hp : p.Admissible)
    (hR : p.controlReproductionNumber = 1) (hW : ∀ y, 0 < y → 0 < p.W y) {Y : ℝ} (hY : 0 < Y) :
    ∃ ε > 0, ∀ a, p.α < a → a < p.α + ε → ∀ S A I,
      ({ p with α := a } : Params).IsEquilibrium S A I → 0 < A →
      A < Y ∧ 0 < ({ p with α := a } : Params).W A := by
  obtain ⟨ε₀, hε₀, hunique⟩ := Params.existsUnique_endemic_near_threshold hp hR hW
  let G (y : ℝ) := 1 + p.η * (deriv p.τ (p.k * y) * p.k) * y
  have hGc : Continuous G := by
    have hcont := hp.contDiff_τ.continuous_deriv le_rfl
    dsimp [G]
    fun_prop
  have hG0 : 0 < G 0 := by simp [G]
  obtain ⟨r, hr, hG⟩ := Metric.eventually_nhds_iff.1
    (hGc.continuousAt.eventually (lt_mem_nhds hG0))
  let y₀ := min (Y / 2) (r / 2)
  have hy₀ : 0 < y₀ := lt_min (half_pos hY) (half_pos hr)
  have hyY : y₀ < Y := (min_le_left _ _).trans_lt (half_lt_self hY)
  have hyr : y₀ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hchi : p.chi y₀ < p.kappa := by
    have hlt := Params.strictAntiOn_chi hp hW (le_refl (0 : ℝ)) hy₀.le hy₀
    rwa [Params.chi_zero hp, hR, one_mul] at hlt
  let f (a : ℝ) := ({ p with α := a } : Params).chi y₀
  have hf : ContinuousAt f p.α := by
    change ContinuousAt (fun a : ℝ =>
      p.piS * a * Real.exp (-(p.η * p.τ (p.k * y₀))) * (p.μ + p.d + p.δ₁ + p.dS) /
      (a * p.k * y₀ / p.N + p.dS)) p.α
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (Params.denom_pos hp hy₀.le).ne'
  obtain ⟨ε₁, hε₁, hnear⟩ := Metric.eventually_nhds_iff.1
    (hf.eventually (gt_mem_nhds hchi))
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun a ha haε S A I hE hA => ?_⟩
  have hqa := hp.withα (hp.α_pos.trans ha)
  let q : Params := {p with α := a}
  have ha₀ : a < p.α + ε₀ := haε.trans_le (add_le_add le_rfl (min_le_left _ _))
  have hfar : q.chi y₀ < q.kappa := by
    apply hnear (y := a)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ha)]
    have ha₁ := haε.trans_le (add_le_add le_rfl (min_le_right ε₀ ε₁))
    linarith only [ha₁]
  have hRq : 1 < q.controlReproductionNumber := by
    have h := p.controlReproductionNumber_withα a
    change q.controlReproductionNumber * p.α = a * p.controlReproductionNumber at h
    rw [hR, mul_one] at h
    rw [← mul_lt_mul_iff_of_pos_right hp.α_pos, one_mul, h]
    exact ha
  have hstart : q.kappa < q.chi 0 := by
    rw [Params.chi_zero hqa]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hRq (Params.kappa_pos hqa)
  obtain ⟨a₀, haSet, haEq⟩ := intermediate_value_Icc' hy₀.le
    ((Params.continuousOn_chi hqa).mono Icc_subset_Ici_self) ⟨hfar.le, hstart.le⟩
  have haPos : 0 < a₀ := haSet.1.lt_of_ne fun he => hstart.ne' (he ▸ haEq)
  obtain ⟨s₀, i₀, he₀⟩ := Params.exists_isEquilibrium_of_chi_eq hqa haPos haEq
  obtain ⟨e, -, he⟩ := hunique a ha ha₀
  have hmatch : (S, A, I) = (s₀, a₀, i₀) :=
    (he _ ⟨hA, hE⟩).trans (he _ ⟨haPos, he₀⟩).symm
  have hA₀ : A ≤ y₀ := (congrArg (fun e : ℝ × ℝ × ℝ => e.2.1) hmatch).le.trans haSet.2
  have hGA : 0 < G A := hG (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hA]
    exact hA₀.trans_lt hyr)
  refine ⟨hA₀.trans_lt hyY, ?_⟩
  have heq : q.W A = p.W A + (a - p.α) * (p.k / p.N) * G A := by
    unfold Params.W
    change p.η * deriv (fun z => p.τ (p.k * z)) A * (a * p.k * A / p.N + p.dS) +
      a * p.k / p.N = _
    rw [Params.deriv_ν hp]
    dsimp [G]
    ring
  rw [heq]
  exact add_pos (hW A hA)
    (mul_pos (mul_pos (sub_pos.2 ha) (div_pos (Params.k_pos hp) hp.N_pos)) hGA)

end

section

private theorem charOp_elim {p : Params} (hp : p.Admissible) {S J : ℝ} (hJ : 0 ≤ J) {z : ℂ}
    (hz : 0 ≤ z.re) {v : V3} (h : charOp (linA p S J) (linB p S J) (p.τ J) z v = 0) :
    v = 0 ∨ z + ((p.δ + p.dS : ℝ) : ℂ) + (qq p S J : ℂ) * ratio (p.μ + p.d + p.dS) p.δ₁ z -
      ((surv p J 0 * (p.α / p.N * S) : ℝ) : ℂ) * Complex.exp (-(z * p.τ J)) *
        ratio (p.μ + p.d + p.dS) p.δ₁ z *
        ((z + p.dS) / (z + ((p.α / p.N * J : ℝ) : ℂ) + p.dS)) = 0 := by
  have hb : 0 < p.μ + p.d + p.dS := by
    linarith [hp.dS_pos, hp.μ_nonneg, hp.d_nonneg]
  have hj : 0 ≤ p.α / p.N * J := mul_nonneg (div_pos hp.α_pos hp.N_pos).le hJ
  have h0 := congrArg (fun w : V3 => w 0) h
  have h1 := congrArg (fun w : V3 => w 1) h
  have h2 := congrArg (fun w : V3 => w 2) h
  unfold charOp linA linB at h0 h1 h2
  rw [opA_apply, opB_apply] at h0 h1 h2
  generalize Complex.exp (-(z * p.τ J)) = e at *
  generalize p.α / p.N * J = j at *
  generalize p.α / p.N * S = s at *
  generalize qq p S J = q at *
  generalize surv p J 0 = E at *
  generalize p.δ + p.dS = a at *
  generalize p.μ + p.d + p.dS = b at *
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h0 h1 h2
  obtain ⟨g1, g2⟩ := eliminate (a := a) (q := q) (e := e) (u₁ := v 0) (u₂ := v 1) (u₃ := v 2)
    (δ := p.δ₁) hb hp.dS_pos hj (rfl : E * s = E * s) hz
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)
  rcases mul_eq_zero.1 g2 with g | g
  · exact Or.inr g
  · obtain ⟨g3, g4⟩ := g1 g
    exact Or.inl (v3_ext g3 g g4)

private theorem unstable_of_neg {p : Params} (hp : p.Admissible) {S A I : ℝ}
    (hE : p.IsEquilibrium S A I)
    (hS : 0 < S) (hA : 0 ≤ A) (hI : 0 ≤ I)
    (h0 : p.δ + p.dS + qq p S (A + I) * (1 + p.δ₁ / (p.μ + p.d + p.dS)) <
      surv p (A + I) 0 * (p.α / p.N * S) * (1 + p.δ₁ / (p.μ + p.d + p.dS)) *
        (p.dS / (p.α / p.N * (A + I) + p.dS))) : ¬ p.IsStable S A I := by
  have hdS := hp.dS_pos; have hδ₁ := hp.δ₁_nonneg
  have hτ := hp.τ_nonneg (A + I)
  have hJ : 0 ≤ A + I := add_nonneg hA hI
  have hc : 0 < p.α / p.N := div_pos hp.α_pos hp.N_pos
  have hE0 : 0 < surv p (A + I) 0 := Real.exp_pos _
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  have hb : 0 < p.μ + p.d + p.dS := by linarith [hp.μ_nonneg, hp.d_nonneg]
  have hj : 0 ≤ p.α / p.N * (A + I) := by positivity
  have hm : 0 ≤ surv p (A + I) 0 * (p.α / p.N * S) := by positivity
  obtain ⟨lam, hl, hleq⟩ := exists_real_root ha hb hδ₁ hdS hj hτ hm h0
  set g := 1 + p.δ₁ / (lam + (p.μ + p.d + p.dS)) with hg
  set u₁ := -(p.α / p.N * S * g) / (lam + p.α / p.N * (A + I) + p.dS) with hu₁
  set u₃ := p.δ₁ / (lam + (p.μ + p.d + p.dS)) with hu₃
  have hu₃0 : 0 ≤ u₃ := by positivity
  have hv₀ : emb u₁ 1 u₃ ≠ 0 := by
    intro h
    have := congrArg (fun w : V3 => w 1) h
    simp [emb] at this
  have hchar : (lam : ℂ) • emb u₁ 1 u₃ = linA p S (A + I) (emb u₁ 1 u₃) +
      ((Real.exp (-(lam * p.τ (A + I))) : ℝ) : ℂ) • linB p S (A + I) (emb u₁ 1 u₃) := by
    have hD : lam + p.α / p.N * (A + I) + p.dS ≠ 0 := by positivity
    have hB : lam + (p.μ + p.d + p.dS) ≠ 0 := by positivity
    unfold linA linB
    rw [opA_apply, opB_apply]
    generalize Real.exp (-(lam * p.τ (A + I))) = e at *
    generalize p.α / p.N * (A + I) = j at *
    generalize p.α / p.N * S = s at *
    generalize qq p S (A + I) = q at *
    generalize surv p (A + I) 0 = E at *
    generalize p.δ + p.dS = a at *
    generalize p.μ + p.d + p.dS = b at *
    have r0 : lam * u₁ = -((j + p.dS) * u₁) - s * (1 + u₃) + e * 0 := by
      have : u₁ * (lam + j + p.dS) = -(s * g) := by rw [hu₁, div_mul_cancel₀ _ hD]
      linear_combination this
    have r1 : lam * 1 = -(q * (1 + u₃)) - a * 1 +
        (e * (E * j * u₁) + e * (E * s * (1 + u₃))) := by
      have h1 : (lam + p.dS) / (lam + j + p.dS) = 1 - j / (lam + j + p.dS) := by
        field_simp; ring
      have h2 : u₁ = -(s * g) * (1 / (lam + j + p.dS)) := by rw [hu₁]; ring
      rw [h1] at hleq
      rw [h2]
      linear_combination hleq
    have r2 : lam * u₃ = p.δ₁ * 1 - b * u₃ + e * 0 := by
      have : u₃ * (lam + b) = p.δ₁ := by rw [hu₃, div_mul_cancel₀ _ hB]
      linear_combination this
    refine v3_ext ?_ ?_ ?_
    · have := congrArg (fun r : ℝ => (r : ℂ)) r0
      simpa [emb] using this
    · have := congrArg (fun r : ℝ => (r : ℂ)) r1
      simpa [emb] using this
    · have := congrArg (fun r : ℝ => (r : ℂ)) r2
      simpa [emb] using this
  obtain ⟨z₁, hz₁⟩ := entire_ne (q := qq p S (A + I)) ha hb hδ₁ hdS hj hτ hm
  obtain ⟨γ, hγ0, hγl, hγ⟩ := exists_good_line hτ (entire_differentiable _ _ _ _ _ _ _ _) hz₁
    (A₀ := linA p S (A + I)) (A₁ := linB p S (A + I)) (fun z hz v hv hv0 => by
      rw [entire_eq hb hdS hj hz.le, (charOp_elim hp hJ hz.le hv).resolve_left hv0, zero_mul]) hl
  obtain ⟨C, hC, hres⟩ := exists_resolvent_bound hτ (Z := {z : ℂ | z.re = γ})
    (A₀ := linA p S (A + I)) (A₁ := linB p S (A + I))
    (isClosed_eq Complex.continuous_re continuous_const) (fun z hz => by
      rw [mem_ofPred_eq] at hz; rw [hz]; exact hγ0.le) (fun z hz v hv => by
      rw [mem_ofPred_eq] at hz
      have : z = (γ : ℂ) + (z.im : ℂ) * Complex.I := by rw [← hz]; exact (Complex.re_add_im z).symm
      rw [this] at hv
      exact hγ _ _ hv)
  obtain ⟨ε, hε, hesc⟩ := linearized_instability hτ (model_lin hp S (A + I)) hγ0 hγl hC
    (fun ω v => hres _ (by simp) v) hv₀ hchar
  refine not_isLyapunovStable_of_escape (ε := ε / 3) (by positivity) fun δ' hδ' => ?_
  set N := |u₁| + 1 + |u₃| with hN
  have hN1 : 0 < N := by positivity
  have hvN : ‖emb u₁ 1 u₃‖ ≤ N := by simpa using emb_norm_le u₁ 1 u₃
  set ρ := min (ε / N) (min (δ' / (2 * N)) (S / N)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ * N ≤ ε := by
    rw [← le_div_iff₀ hN1]; exact min_le_left _ _
  have hρδ : ρ * N < δ' := by
    have h1 : ρ ≤ δ' / (2 * N) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ρ * N ≤ δ' / 2 := by
      calc ρ * N ≤ δ' / (2 * N) * N := by gcongr
        _ = δ' / 2 := by field_simp
    linarith
  have hρS : ρ * N ≤ S := by
    rw [← le_div_iff₀ hN1]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hn1 : |u₁| ≤ N := by rw [hN]; linarith [abs_nonneg u₃]
  have hn3 : |u₃| ≤ N := by rw [hN]; linarith [abs_nonneg u₁]
  have hn2 : 1 ≤ N := by rw [hN]; linarith [abs_nonneg u₁, abs_nonneg u₃]
  set ex : ℝ → ℝ := fun t => Real.exp (lam * t) with hex
  have hex0 : ∀ t, 0 < ex t := fun t => Real.exp_pos _
  have hex1 : ∀ t ≤ 0, ex t ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.le ht)
  have hexL : ∀ s ≤ 0, ∀ t ≤ 0, |ex t - ex s| ≤ lam * |t - s| := by
    have key : ∀ s t, s ≤ t → t ≤ 0 → |ex t - ex s| ≤ lam * |t - s| := by
      intro s t hst ht
      have h1 : ex s = ex t * Real.exp (lam * (s - t)) := by
        simp only [hex]; rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (lam * (s - t))
      have h3 : ex s ≤ ex t := Real.exp_le_exp.2 (by gcongr)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h1]
      have h4 : 0 ≤ lam * (t - s) := mul_nonneg hl.le (by linarith)
      have h5 : ex t * (lam * (t - s)) ≤ 1 * (lam * (t - s)) := by gcongr; exact hex1 t ht
      nlinarith [mul_le_mul_of_nonneg_left h2 (hex0 t).le]
    intro s hs t ht
    rcases le_total s t with h | h
    · exact key s t h ht
    · rw [abs_sub_comm, abs_sub_comm t]; exact key t s h hs
  have hsm : ∀ t ≤ 0, ∀ w, |w| ≤ N → |ex t * (ρ * w)| ≤ ρ * N := by
    intro t ht w hw
    rw [abs_mul, abs_mul, abs_of_pos (hex0 t), abs_of_pos hρ0]
    calc _ ≤ 1 * (ρ * N) := by gcongr; exact hex1 t ht
      _ = _ := one_mul _
  have hdiff : ∀ s ≤ 0, ∀ t ≤ 0, ∀ w r : ℝ, |w| ≤ N →
      |r + ex t * (ρ * w) - (r + ex s * (ρ * w))| ≤ lam * (ρ * N) * |t - s| := by
    intro s hs t ht w r hw
    rw [show r + ex t * (ρ * w) - (r + ex s * (ρ * w)) = (ex t - ex s) * (ρ * w) by ring,
      abs_mul, abs_mul, abs_of_pos hρ0]
    calc _ ≤ lam * |t - s| * (ρ * N) := by gcongr; exact hexL s hs t ht
      _ = _ := by ring
  obtain ⟨x, hx, hxh⟩ := exists_model_solution p hp
    (φ := fun t => (S + ex t * (ρ * u₁), A + ex t * (ρ * 1), I + ex t * (ρ * u₃)))
    (B := S + A + I + ρ * N) (L := lam * (ρ * N)) (by positivity) (by positivity)
    (fun t ht => by
      have e1 := abs_le.1 (hsm t ht u₁ hn1)
      have e2 := abs_le.1 (hsm t ht 1 (by simpa using hn2))
      have e3 := abs_le.1 (hsm t ht u₃ hn3)
      change max |_| (max |_| |_|) ≤ _
      refine max_le (abs_le.2 ⟨by linarith, by linarith⟩)
        (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)))
    (fun s hs t ht => by
      change max |_| (max |_| |_|) ≤ _
      exact max_le (hdiff s hs t ht u₁ S hn1)
        (max_le (hdiff s hs t ht 1 A (by simpa using hn2)) (hdiff s hs t ht u₃ I hn3)))
    (fun t ht => by
      have e1 := abs_le.1 (hsm t ht u₁ hn1)
      have e2 := hex0 t
      refine ⟨by simp only; linarith, by simp only; positivity, by simp only; positivity⟩)
  obtain ⟨hc', hd⟩ := model_deriv hE hx
  have hhist : ∀ t ≤ 0, emb ((x t).1 - S) ((x t).2.1 - A) ((x t).2.2 - I) =
      ((Real.exp (lam * t) : ℝ) : ℂ) • ((ρ : ℂ) • emb u₁ 1 u₃) := by
    intro t ht
    rw [hxh t ht]
    simp only [hex, add_sub_cancel_left]
    generalize Real.exp (lam * t) = e
    refine v3_ext ?_ ?_ ?_ <;> simp [emb]
  refine ⟨x, hx, fun s hs => ?_, ?_⟩
  · refine lt_of_le_of_lt (dist_le_emb (x s) S A I) ?_
    rw [hhist s hs, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hex0 s).le, Real.norm_of_nonneg hρ0.le]
    refine lt_of_le_of_lt ?_ hρδ
    calc _ ≤ 1 * (ρ * N) := by gcongr; exact hex1 s hs
      _ = _ := one_mul _
  · obtain ⟨t, ht, hεt⟩ := hesc ρ hρ0 ((by gcongr : _ ≤ ρ * N).trans hρε) _ hc' hhist hd
    exact ⟨t, ht, by linarith [emb_le_dist (x t) S A I]⟩

end

section

private theorem rate_identity {p : Params} (hp : p.Admissible) :
    p.controlReproductionNumber * (p.δ + p.dS) =
      surv p (0 + 0) 0 * (p.α / p.N * (p.piS / p.dS)) * (1 + p.δ₁ / (p.μ + p.d + p.dS)) := by
  have hdS := hp.dS_pos; have hN := hp.N_pos
  have ha : p.δ + p.dS ≠ 0 := by linarith [hp.δ_nonneg]
  have hb : p.μ + p.d + p.dS ≠ 0 := by linarith [hp.μ_nonneg, hp.d_nonneg]
  unfold Params.controlReproductionNumber surv
  rw [add_zero, add_zero]
  field_simp

private theorem qq_zero (p : Params) (S : ℝ) : qq p S (0 + 0) = 0 := by simp [qq]

private theorem diseaseFree_stable {p : Params} (hp : p.Admissible)
    (hR : p.controlReproductionNumber < 1) :
    p.IsLocallyAsymptoticallyStable (p.piS / p.dS) 0 0 := by
  have hdS := hp.dS_pos
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  have hb : 0 < p.μ + p.d + p.dS := by linarith [hp.μ_nonneg, hp.d_nonneg]
  have hc : 0 < p.α / p.N := div_pos hp.α_pos hp.N_pos
  have hS : 0 < p.piS / p.dS := div_pos hp.piS_pos hdS
  have hE0 : 0 < surv p (0 + 0) 0 := Real.exp_pos _
  refine stable_of_roots hp (Params.isEquilibrium_diseaseFree hp) fun z hz v hv => ?_
  refine (charOp_elim hp (by norm_num) hz hv).resolve_right fun h => ?_
  refine reduced_ne ha hb hp.δ₁_nonneg hdS (by simp) (hp.τ_nonneg _) (by positivity)
    (Or.inl ⟨qq_zero p _, ?_⟩) hz (sub_eq_zero.1 h)
  rw [← rate_identity hp]
  calc _ < 1 * (p.δ + p.dS) := by gcongr
    _ = _ := one_mul _

private theorem diseaseFree_unstable {p : Params} (hp : p.Admissible)
    (hR : 1 < p.controlReproductionNumber) : ¬ p.IsStable (p.piS / p.dS) 0 0 := by
  have hdS := hp.dS_pos
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  refine unstable_of_neg hp (Params.isEquilibrium_diseaseFree hp) (div_pos hp.piS_pos hdS)
    le_rfl le_rfl ?_
  rw [qq_zero, ← rate_identity hp, zero_mul, add_zero, add_zero, mul_zero, zero_add,
    div_self hdS.ne', mul_one]
  exact lt_mul_of_one_lt_left ha hR

private theorem endemic_facts {p : Params} (hp : p.Admissible) {S A I : ℝ}
    (hE : p.IsEquilibrium S A I)
    (hA : 0 < A) : 0 < S ∧ 0 ≤ I ∧ A + I = p.k * A ∧
      surv p (A + I) 0 * (p.α / p.N * S) * (1 + p.δ₁ / (p.μ + p.d + p.dS)) = p.δ + p.dS ∧
      (p.δ + p.dS) * A * p.W A = qq p S (A + I) * (1 + p.δ₁ / (p.μ + p.d + p.dS)) *
        (p.α / p.N * (A + I) + p.dS) + (p.δ + p.dS) * (p.α / p.N * (A + I)) := by
  have hdS := hp.dS_pos; have hN := hp.N_pos; have hδ₁ := hp.δ₁_nonneg
  have hb : 0 < p.μ + p.d + p.dS := by linarith [hp.μ_nonneg, hp.d_nonneg]
  obtain ⟨hI, hS, -⟩ := (Params.isEquilibrium_iff hp hA).1 hE
  have hk : p.k = 1 + p.δ₁ / (p.μ + p.d + p.dS) := by
    unfold Params.k
    field_simp
    ring
  have hJ : A + I = p.k * A := by rw [hI, hk]; ring
  have hs0 : surv p (A + I) 0 = Real.exp (-(p.η * p.τ (A + I))) := by simp [surv]
  have h2 : surv p (A + I) 0 * (p.α / p.N * S) * (A + I) = (p.δ + p.dS) * A := by
    rw [hs0]
    linear_combination hE.2.1
  have hmk : surv p (A + I) 0 * (p.α / p.N * S) * p.k = p.δ + p.dS := by
    refine mul_right_cancel₀ hA.ne' ?_
    rw [← h2, hJ]; ring
  refine ⟨?_, ?_, hJ, by rw [← hk]; exact hmk, ?_⟩
  · rw [hS]; exact div_pos hp.piS_pos (Params.denom_pos hp hA.le)
  · rw [hI]; positivity
  · have hq : qq p S (A + I) = p.η * deriv p.τ (A + I) * ((p.δ + p.dS) * A) := by
      rw [← h2, qq]; ring
    rw [hq, ← hk]
    unfold Params.W
    rw [Params.deriv_ν hp, ← hJ]
    have h3 : p.α * p.k * A / p.N = p.α / p.N * (A + I) := by rw [hJ]; ring
    rw [h3]
    linear_combination (-(p.δ + p.dS) * (p.α / p.N)) * hJ

private theorem endemic_unstable {p : Params} (hp : p.Admissible) {S A I : ℝ}
    (hE : p.IsEquilibrium S A I) (hA : 0 < A) (hW : p.W A < 0) : ¬ p.IsStable S A I := by
  obtain ⟨hS, hI, hJ, hmk, hWA⟩ := endemic_facts hp hE hA
  have hdS := hp.dS_pos
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  have hj : 0 ≤ p.α / p.N * (A + I) :=
    mul_nonneg (div_pos hp.α_pos hp.N_pos).le (add_nonneg hA.le hI)
  have hD : 0 < p.α / p.N * (A + I) + p.dS := by linarith
  refine unstable_of_neg hp hE hS hA.le hI ?_
  rw [hmk, ← mul_div_assoc, lt_div_iff₀ hD]
  have : (p.δ + p.dS) * A * p.W A < 0 := mul_neg_of_pos_of_neg (by positivity) hW
  linarith

private theorem endemic_stable {p : Params} (hp : p.Admissible) {S A I : ℝ}
    (hE : p.IsEquilibrium S A I) (hA : 0 < A) (hW : 0 < p.W A)
    (h1 : (p.δ + p.dS) * (p.α / p.N * (p.k * A)) ≤ p.dS ^ 2)
    (h2 : 2 * (p.δ + p.dS) ^ 2 * (p.α / p.N * (p.k * A)) ≤ p.dS ^ 3) :
    p.IsLocallyAsymptoticallyStable S A I := by
  obtain ⟨hS, hI, hJ, hmk, hWA⟩ := endemic_facts hp hE hA
  have hdS := hp.dS_pos
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  have hb : 0 < p.μ + p.d + p.dS := by linarith [hp.μ_nonneg, hp.d_nonneg]
  have hc : 0 < p.α / p.N := div_pos hp.α_pos hp.N_pos
  have hE0 : 0 < surv p (A + I) 0 := Real.exp_pos _
  have hJ0 : 0 < A + I := by linarith
  have hj : 0 < p.α / p.N * (A + I) := by positivity
  rw [← hJ] at h1 h2
  refine stable_of_roots hp hE fun z hz v hv => ?_
  refine (charOp_elim hp hJ0.le hz hv).resolve_right fun h => ?_
  refine reduced_ne ha hb hp.δ₁_nonneg hdS hj.le (hp.τ_nonneg _) (by positivity)
    (Or.inr ⟨hmk, hj, ?_, h1, h2⟩) hz (sub_eq_zero.1 h)
  have : 0 < (p.δ + p.dS) * A * p.W A := by positivity
  linarith

private theorem near_threshold {p : Params} (hp : p.Admissible)
    (hR : p.controlReproductionNumber = 1)
    (hW : ∀ y, 0 < y → 0 < p.W y) :
    ∃ ε > 0, ∀ a, p.α < a → a < p.α + ε → ∀ S A I,
      ({ p with α := a } : Params).IsEquilibrium S A I → 0 < A →
        ({ p with α := a } : Params).IsLocallyAsymptoticallyStable S A I := by
  have hdS := hp.dS_pos; have hN := hp.N_pos; have hα := hp.α_pos
  have ha : 0 < p.δ + p.dS := by linarith [hp.δ_nonneg]
  have hk := Params.k_pos hp
  set c := (p.α + 1) / p.N * p.k with hc
  have hc0 : 0 < c := by positivity
  set m := min (p.dS ^ 2 / (p.δ + p.dS)) (p.dS ^ 3 / (2 * (p.δ + p.dS) ^ 2)) with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨ε, hε, h⟩ := endemic_slope_near_threshold p hp hR hW (Y := m / c) (by positivity)
  refine ⟨min ε 1, by positivity, fun a hαa haε S A I hE hA => ?_⟩
  have ha0 : 0 < a := hα.trans hαa
  obtain ⟨hAY, hWA⟩ := h a hαa (by linarith [min_le_left ε 1]) S A I hE hA
  have hj : a / p.N * (p.k * A) ≤ m := by
    have h1 : a ≤ p.α + 1 := by linarith [min_le_right ε 1]
    calc a / p.N * (p.k * A) ≤ (p.α + 1) / p.N * (p.k * A) := by gcongr
      _ = A * c := by rw [hc]; ring
      _ ≤ m := ((lt_div_iff₀ hc0).1 hAY).le
  refine endemic_stable (hp.withα ha0) hE hA hWA ?_ ?_
  · have h1 := hj.trans (min_le_left _ _)
    rw [le_div_iff₀ ha] at h1
    change (p.δ + p.dS) * (a / p.N * (p.k * A)) ≤ p.dS ^ 2
    linarith
  · have h1 := hj.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    change 2 * (p.δ + p.dS) ^ 2 * (a / p.N * (p.k * A)) ≤ p.dS ^ 3
    linarith

end

end WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted

open Domains.Biology.Epidemiology.ThresholdDelayEpidemic

/-- **Stability of the equilibria of the threshold-delay COVID-19 model** (Qesmi and Hammoumi
2021; statement numbers of arXiv:2012.05998). Let the parameters `p` be admissible
(`Params.Admissible`: `π_S, d_S, α, N > 0`, `δ, δ₁, μ, d, η ≥ 0`, and `τ ≥ 0` continuously
differentiable), let `R_c` be the control reproduction number (`Params.controlReproductionNumber`)
and `W` the slope factor (`Params.W`). Stability is that of the model's solutions with continuous
histories on `(-∞, 0]` (`Params.IsStable`, `Params.IsLocallyAsymptoticallyStable`). Then:

1. (Theorem 3) If `R_c < 1`, the disease-free equilibrium `(π_S / d_S, 0, 0)` is locally
   asymptotically stable; if `R_c > 1`, it is unstable.
2. (Theorem 5 and its proof) Every endemic equilibrium `(S, A, I)` (an equilibrium with `A > 0`)
   with `W(A) < 0` is unstable. By `Params.hasDerivAt_chi`, `W(A) < 0` means that the endemic
   equilibrium function `Params.chi` has a positive derivative at `A`. Theorem 5 states the
   instability of one of two endemic equilibria, which its proof takes to be the smaller, at which
   `χ` crosses `κ` upward; that proof uses only the sign of this derivative.
3. (Theorem 4) If `R_c = 1` and `W(y) > 0` for every `y > 0`, then there is `ε > 0` such that for
   every transmission rate `a` with `α < a < α + ε`, every endemic equilibrium of the model with
   transmission rate `a` in place of `α` is locally asymptotically stable for that model. Its
   control reproduction number is `a / α > 1` (`Params.controlReproductionNumber_withα`), and for
   `ε` small enough it has exactly one endemic equilibrium
   (`Params.existsUnique_endemic_near_threshold`). -/
public theorem equilibrium_stability (p : Params) (hp : p.Admissible) :
    (p.controlReproductionNumber < 1 → p.IsLocallyAsymptoticallyStable (p.piS / p.dS) 0 0) ∧
    (1 < p.controlReproductionNumber → ¬ p.IsStable (p.piS / p.dS) 0 0) ∧
    (∀ S A I, p.IsEquilibrium S A I → 0 < A → p.W A < 0 → ¬ p.IsStable S A I) ∧
    (p.controlReproductionNumber = 1 → (∀ y, 0 < y → 0 < p.W y) →
      ∃ ε > 0, ∀ a, p.α < a → a < p.α + ε → ∀ S A I,
        ({ p with α := a } : Params).IsEquilibrium S A I → 0 < A →
          ({ p with α := a } : Params).IsLocallyAsymptoticallyStable S A I) :=
  ⟨diseaseFree_stable hp, diseaseFree_unstable hp,
    fun _ _ _ hE hA hW => endemic_unstable hp hE hA hW, near_threshold hp⟩

end WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted
