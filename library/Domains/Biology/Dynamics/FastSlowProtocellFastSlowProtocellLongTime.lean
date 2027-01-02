/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.FastSlowProtocell
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Long-time behavior of the fast–slow protocell PDE

The long-time convergence theorem `fastSlow_protocell_longTime` is Proposition 2.2 of
Cooney, Rossine, Morris and Levin, *A PDE Model for Protocell Evolution and the Origin of
Chromosomes via Multilevel Selection* (2022).
-/

@[expose] public section

namespace WantedExt.Biology.FastSlowProtocellWanted

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Hölder exponent of the initial measure `μ₀` near the all-slow composition `x = 1`:
`θ = inf {Θ ≥ 0 : lim_{x → 0⁺} μ₀([1 - x, 1]) / x ^ Θ = C_Θ for some C_Θ ∈ (0, ∞)}`,
the limit being a finite positive constant.
It measures how much initial mass sits near `x = 1`. -/
noncomputable def holderExponentNearOne (μ₀ : Measure ℝ) : ℝ :=
  sInf {Θ : ℝ | 0 ≤ Θ ∧ ∃ L : ℝ, 0 < L ∧
    Tendsto (fun x : ℝ => (μ₀ (Set.Icc (1 - x) 1)).toReal / Real.rpow x Θ)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds L)}

/-- Weak measure-valued solution of the fast–slow protocell PDE
`∂f/∂t = ∂/∂x[s x (1 - x) f] + λ f [G_FS - ⟨G_FS⟩]` with initial measure `μ₀`.
Each `μ t` for `t ≥ 0` is a probability measure supported on `[0, 1]`, `μ 0 = μ₀`,
and for every `C¹` test function `φ` the pairing `t ↦ ∫ φ dμ t` has, at each `t ≥ 0`,
the one-sided derivative within `Set.Ici 0` given by
`∫ (-s x (1 - x) φ'(x) + λ (G_FS(x) - ⟨G_FS⟩_{μ t}) φ(x)) dμ t`. -/
def IsProtocellSolution (s η lam : ℝ) (μ₀ : Measure ℝ) (μ : ℝ → Measure ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsProbabilityMeasure (μ t)) ∧
  (∀ t, 0 ≤ t → μ t (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
  μ 0 = μ₀ ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun u : ℝ => ∫ x, φ x ∂μ u)
      (∫ x, (-s * x * (1 - x) * deriv φ x +
        lam * (fastSlowFitness η x - ∫ y, fastSlowFitness η y ∂μ t) * φ x) ∂μ t)
      (Set.Ici 0) t

/-- Normalizing constant
`Z̃ = ∫₀¹ x ^ ((λ / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) * exp(-λ * η * x / s) dx`,
the integral of the unnormalized steady-state density over `(0, 1)`. -/
noncomputable def protocellNormalizingConst (s η lam θ : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ x ∂volume

/-- The Beta-type steady-state measure on `(0, 1)` with an exponential tilt, a probability
law in the integrable regime (`s, λ, θ > 0`, `0 ≤ η < 1` and `s θ < λ (1 - η)`):
`Z̃⁻¹ x ^ ((λ / s) * (1 - η) - θ - 1) (1 - x) ^ (θ - 1) exp(-λ * η * x / s) dx` on `(0, 1)`,
the unnormalized density divided by `Z̃` against Lebesgue measure, with density zero outside
`(0, 1)` and wherever that quotient is negative. -/
noncomputable def protocellSteadyState (s η lam θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    if x ∈ Set.Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (protocellSteadyDensity s η lam θ x /
        protocellNormalizingConst s η lam θ)
    else 0

/-- Weak convergence `μ t ⇀ ν` as `t → ∞`: `∫ g dμ t → ∫ g dν` for every bounded continuous
`g : ℝ → ℝ`. -/
def TendstoWeakly (μ : ℝ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    Tendsto (fun t : ℝ => ∫ x, g x ∂μ t) atTop (nhds (∫ x, g x ∂ν))

private lemma holderExponent_spec {μ₀ : Measure ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hHolder : holderExponentNearOne μ₀ = θ) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L) := by
  let A : Set ℝ := {α | 0 ≤ α ∧ ∃ L : ℝ, 0 < L ∧
    Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ α) (𝓝[>] 0) (𝓝 L)}
  change sInf A = θ at hHolder
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at hHolder
    exact hθ.ne' hHolder.symm
  have hle : ∀ {α β}, α ∈ A → β ∈ A → α ≤ β := by
    intro α β hα hβ
    by_contra! hlt
    obtain ⟨_, L, _, hα⟩ := hα
    obtain ⟨_, M, hM, hβ⟩ := hβ
    have hrpow : Tendsto (fun r : ℝ => r ^ (α - β)) (𝓝[>] 0) (𝓝 0) := by
      have hh := (Real.continuousAt_rpow_const 0 (α - β)
        (Or.inr (sub_pos.mpr hlt).le)).tendsto
      rw [Real.zero_rpow (sub_pos.mpr hlt).ne'] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ β)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul := hα.mul hrpow
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r at hr
      rw [Real.rpow_sub hr]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hr α), ne_of_gt (Real.rpow_pos_of_pos hr β)]
    exact hM.ne' (tendsto_nhds_unique hβ hzero)
  obtain ⟨α, hα⟩ := hne
  have hA : A = {α} := by
    ext β
    simp only [mem_singleton_iff]
    exact ⟨fun hβ => le_antisymm (hle hβ hα) (hle hα hβ), fun h => h ▸ hα⟩
  rw [hA, csInf_singleton] at hHolder
  exact (hHolder ▸ hα).2

private noncomputable def flowDenom (s t x : ℝ) : ℝ :=
  1 - x + Real.exp (-s * t) * x

private noncomputable def compositionFlow (s t x : ℝ) : ℝ :=
  Real.exp (-s * t) * x / flowDenom s t x

private noncomputable def fitnessWeight (s η lam t x : ℝ) : ℝ :=
  flowDenom s t x ^ (-(lam / s * (1 - η))) *
    Real.exp (lam / s * η * (x - compositionFlow s t x))

private lemma flowDenom_pos {s t x : ℝ} (hx : x ∈ Icc 0 1) : 0 < flowDenom s t x := by
  rcases hx.1.eq_or_lt with h | h
  · simp [flowDenom, ← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) (mul_pos (Real.exp_pos _) h)

private lemma compositionFlow_mem {s t x : ℝ} (hx : x ∈ Icc 0 1) :
    compositionFlow s t x ∈ Icc 0 1 := by
  have hd := flowDenom_pos (s := s) (t := t) hx
  constructor
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le hx.1) hd.le
  · rw [compositionFlow, div_le_one hd]
    exact le_add_of_nonneg_left (sub_nonneg.mpr hx.2)

private lemma hasDerivAt_flowDenom_time (s t x : ℝ) :
    HasDerivAt (fun u => flowDenom s u x) (-s * (Real.exp (-s * t) * x)) t := by
  have he := (((hasDerivAt_id t).const_mul (-s)).exp).mul_const x
  convert (hasDerivAt_const t (1 - x)).add he using 1
  · rfl
  · simp only [id_eq, mul_one, zero_add]
    ring

private lemma hasDerivAt_compositionFlow_time {s t x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun u => compositionFlow s u x)
      (-s * compositionFlow s t x * (1 - compositionFlow s t x)) t := by
  have hd := (flowDenom_pos (s := s) (t := t) hx).ne'
  have he := (((hasDerivAt_id t).const_mul (-s)).exp).mul_const x
  simp only [id_eq, mul_one] at he
  convert he.div (hasDerivAt_flowDenom_time s t x) hd using 1
  · rfl
  · simp only [compositionFlow]
    field_simp [hd]
    ring

private lemma hasDerivAt_fitnessWeight_time {s η lam t x : ℝ} (hs : s ≠ 0)
    (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun u => fitnessWeight s η lam u x)
      (lam * fastSlowFitness η (compositionFlow s t x) * fitnessWeight s η lam t x) t := by
  have hd := (flowDenom_pos (s := s) (t := t) hx).ne'
  have hPow := (hasDerivAt_flowDenom_time s t x).rpow_const
    (p := -(lam / s * (1 - η))) (Or.inl hd)
  have hExp := (((hasDerivAt_const t x).sub
    (hasDerivAt_compositionFlow_time (s := s) (t := t) hx)).const_mul (lam / s * η)).exp
  convert hPow.mul hExp using 1
  · rfl
  · simp only [fitnessWeight, fastSlowFitness, Pi.sub_apply, zero_sub]
    rw [Real.rpow_sub_one hd]
    generalize Real.exp (lam / s * η * (x - compositionFlow s t x)) = E
    generalize flowDenom s t x ^ (-(lam / s * (1 - η))) = R
    unfold compositionFlow
    field_simp [hd, hs]
    ring

private noncomputable def tailRadius (a z : ℝ) : ℝ :=
  a * ((1 - z) / (z + a * (1 - z)))

private lemma compositionFlow_ge_iff {s t x z : ℝ}
    (hx : x ∈ Icc 0 1) (hz : z ∈ Ioo 0 1) :
    z ≤ compositionFlow s t x ↔ 1 - tailRadius (Real.exp (-s * t)) z ≤ x := by
  have hD := flowDenom_pos (s := s) (t := t) hx
  have hq : 0 < z + Real.exp (-s * t) * (1 - z) :=
    add_pos hz.1 (mul_pos (Real.exp_pos _) (sub_pos.mpr hz.2))
  have hEq : 1 - tailRadius (Real.exp (-s * t)) z =
      z / (z + Real.exp (-s * t) * (1 - z)) := by
    apply (eq_div_iff hq.ne').mpr
    unfold tailRadius
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hq.ne']
    ring
  rw [compositionFlow, hEq, le_div_iff₀ hD, div_le_iff₀ hq]
  unfold flowDenom
  constructor <;> intro h <;> linarith only [h]

private lemma tendsto_scaled_initial_tail {μ₀ : Measure ℝ} {θ L z : ℝ}
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ)
      (𝓝[>] 0) (𝓝 L)) (hz : z ∈ Ioo 0 1) :
    Tendsto (fun a : ℝ => (μ₀ (Icc (1 - tailRadius a z) 1)).toReal / a ^ θ)
      (𝓝[>] 0) (𝓝 (L * ((1 - z) / z) ^ θ)) := by
  let f : ℝ → ℝ := fun a => (1 - z) / (z + a * (1 - z))
  have hf : ContinuousAt f 0 := by
    apply continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    simpa using hz.1.ne'
  have hf0 : f 0 = (1 - z) / z := by simp [f]
  have hfpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ 0 < f a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    exact ⟨ha, div_pos (sub_pos.mpr hz.2)
      (add_pos hz.1 (mul_pos ha (sub_pos.mpr hz.2)))⟩
  have hrad : Tendsto (fun a => tailRadius a z) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hfpos.mono fun a h => mul_pos h.1 h.2⟩
    have hc : ContinuousAt (fun a : ℝ => a * f a) 0 := continuousAt_id.mul hf
    have hh := hc.tendsto
    change Tendsto (fun a => tailRadius a z) (𝓝 0) (𝓝 (0 * f 0)) at hh
    rw [zero_mul] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun a => f a ^ θ) (𝓝[>] 0) (𝓝 (((1 - z) / z) ^ θ)) := by
    rw [← hf0]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by
      rw [hf0]
      exact (div_pos (sub_pos.mpr hz.2) hz.1).ne'))).tendsto.comp hf.continuousWithinAt.tendsto
  refine ((hL.comp hrad).mul hpow).congr' ?_
  filter_upwards [hfpos] with a ha
  have hA := (Real.rpow_pos_of_pos ha.1 θ).ne'
  have hF := (Real.rpow_pos_of_pos ha.2 θ).ne'
  change (μ₀ (Icc (1 - tailRadius a z) 1)).toReal / (a * f a) ^ θ * f a ^ θ = _
  rw [Real.mul_rpow ha.1.le ha.2.le]
  field_simp

private lemma flowDenom_zero_time (s x : ℝ) : flowDenom s 0 x = 1 := by
  simp [flowDenom]

private lemma compositionFlow_zero_time (s x : ℝ) : compositionFlow s 0 x = x := by
  simp [compositionFlow, flowDenom_zero_time]

private lemma fitnessWeight_zero_time (s η lam x : ℝ) : fitnessWeight s η lam 0 x = 1 := by
  simp [fitnessWeight, flowDenom_zero_time, compositionFlow_zero_time]

private lemma flowDenom_cocycle {s t u x : ℝ} (hx : x ∈ Icc 0 1) :
    flowDenom s t (compositionFlow s u x) * flowDenom s u x = flowDenom s (t + u) x := by
  have hd := (flowDenom_pos (s := s) (t := u) hx).ne'
  have he : Real.exp (-s * (t + u)) = Real.exp (-s * t) * Real.exp (-s * u) := by
    rw [mul_add, Real.exp_add]
  have hc : compositionFlow s u x * flowDenom s u x = Real.exp (-s * u) * x :=
    div_mul_cancel₀ _ hd
  conv_rhs => rw [flowDenom, he]
  rw [flowDenom, add_mul, sub_mul, mul_assoc, hc, flowDenom]
  ring

private lemma compositionFlow_cocycle {s t u x : ℝ} (hx : x ∈ Icc 0 1) :
    compositionFlow s t (compositionFlow s u x) = compositionFlow s (t + u) x := by
  have he : Real.exp (-s * (t + u)) = Real.exp (-s * t) * Real.exp (-s * u) := by
    rw [mul_add, Real.exp_add]
  conv_rhs => rw [compositionFlow, ← flowDenom_cocycle hx, he]
  conv_lhs => rw [compositionFlow]
  conv_lhs => arg 1; arg 2; rw [compositionFlow]
  have hu := (flowDenom_pos (s := s) (t := u) hx).ne'
  have ht := (flowDenom_pos (s := s) (t := t) (compositionFlow_mem (s := s) (t := u) hx)).ne'
  field_simp [hu, ht]

private lemma fitnessWeight_cocycle {s η lam t u x : ℝ} (hx : x ∈ Icc 0 1) :
    fitnessWeight s η lam t (compositionFlow s u x) * fitnessWeight s η lam u x =
      fitnessWeight s η lam (t + u) x := by
  have hd := flowDenom_pos (s := s) (t := u) hx
  have hdt := flowDenom_pos (s := s) (t := t) (compositionFlow_mem (s := s) (t := u) hx)
  unfold fitnessWeight
  rw [mul_mul_mul_comm, ← Real.mul_rpow hdt.le hd.le, flowDenom_cocycle hx,
    ← Real.exp_add, compositionFlow_cocycle hx]
  congr 2
  ring

-- Extend the rational formula smoothly to all real compositions for use as a test function.
private noncomputable def flowFloor (s t : ℝ) : ℝ :=
  Real.exp (-s * t) / (1 + Real.exp (-s * t))

private noncomputable def smoothDenom (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  let c := flowFloor s z.1
  let d := flowDenom s z.1 z.2
  let χ := Real.smoothTransition (d / c)
  χ * d + (1 - χ) * c

private lemma flowFloor_pos (s t : ℝ) : 0 < flowFloor s t := by
  unfold flowFloor
  positivity

private lemma smoothDenom_pos (s : ℝ) (z : ℝ × ℝ) : 0 < smoothDenom s z := by
  let c := flowFloor s z.1
  let d := flowDenom s z.1 z.2
  let χ := Real.smoothTransition (d / c)
  have hc : 0 < c := flowFloor_pos _ _
  have hχ₀ : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ₁ : χ ≤ 1 := Real.smoothTransition.le_one _
  change 0 < χ * d + (1 - χ) * c
  by_cases hd : 0 < d
  · rcases hχ₀.eq_or_lt with hχ | hχ
    · rw [← hχ, zero_mul, sub_zero, one_mul, zero_add]
      exact hc
    · exact add_pos_of_pos_of_nonneg (mul_pos hχ hd) (mul_nonneg (sub_nonneg.mpr hχ₁) hc.le)
  · have hχ : χ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) hc.le)
    simpa [hχ] using hc

private lemma flowFloor_lt_denom {s t x : ℝ} (hx : x ∈ Icc 0 1) :
    flowFloor s t < flowDenom s t x := by
  have ha := Real.exp_pos (-s * t)
  have h1 : flowFloor s t < 1 := by
    rw [flowFloor, div_lt_one (by positivity)]
    linarith
  have h2 : flowFloor s t < Real.exp (-s * t) := by
    rw [flowFloor, div_lt_iff₀ (by positivity)]
    nlinarith
  unfold flowDenom
  rcases hx.1.eq_or_lt with h | h
  · simpa [← h] using h1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hx.2),
      mul_pos (sub_pos.mpr h2) h]

private lemma smoothDenom_eq {s : ℝ} (z : ℝ × ℝ) (hz : flowFloor s z.1 ≤ flowDenom s z.1 z.2) :
    smoothDenom s z = flowDenom s z.1 z.2 := by
  have h := (one_le_div (flowFloor_pos s z.1)).mpr hz
  simp [smoothDenom, Real.smoothTransition.one_of_one_le h]

private lemma contDiff_flowDenom (s : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun z : ℝ × ℝ => flowDenom s z.1 z.2) := by
  simpa only [flowDenom] using (contDiff_const.sub contDiff_snd).add
    ((contDiff_const.mul contDiff_fst).exp.mul contDiff_snd :
      ContDiff ℝ n (fun z : ℝ × ℝ => Real.exp (-s * z.1) * z.2))

private lemma contDiff_smoothDenom (s : ℝ) (n : ℕ∞) : ContDiff ℝ n (smoothDenom s) := by
  have he : ContDiff ℝ n (fun z : ℝ × ℝ => Real.exp (-s * z.1)) :=
    (contDiff_const.mul contDiff_fst).exp
  have hc : ContDiff ℝ n (fun z : ℝ × ℝ => flowFloor s z.1) :=
    he.div (contDiff_const.add he) (fun _ => by positivity)
  have hd := contDiff_flowDenom s n
  have hχ := Real.smoothTransition.contDiff.comp (hd.div hc (fun _ => (flowFloor_pos _ _).ne'))
  exact (hχ.mul hd).add ((contDiff_const.sub hχ).mul hc)

private noncomputable def characteristicTest (s η lam : ℝ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let y := Real.exp (-s * z.1) * z.2 / smoothDenom s z
  smoothDenom s z ^ (-(lam / s * (1 - η))) *
    Real.exp (lam / s * η * (z.2 - y)) * g y

private lemma contDiff_characteristicTest {s η lam : ℝ} {g : ℝ → ℝ} {n : ℕ∞}
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (characteristicTest s η lam g) := by
  have hd := contDiff_smoothDenom s n
  have hn : ContDiff ℝ n (fun z : ℝ × ℝ => Real.exp (-s * z.1) * z.2) :=
    ((contDiff_const.mul contDiff_fst).exp).mul contDiff_snd
  have hne : ∀ z, smoothDenom s z ≠ 0 := fun z => (smoothDenom_pos s z).ne'
  have hy := hn.div hd hne
  exact ((hd.rpow_const_of_ne hne).mul
    ((contDiff_const.mul (contDiff_snd.sub hy)).exp)).mul (hg.comp hy)

private lemma characteristicTest_eq {s η lam t x : ℝ} {g : ℝ → ℝ} (hx : x ∈ Icc 0 1) :
    characteristicTest s η lam g (t, x) =
      fitnessWeight s η lam t x * g (compositionFlow s t x) := by
  have hd := smoothDenom_eq (t, x) (flowFloor_lt_denom (s := s) (t := t) hx).le
  simp only [characteristicTest, hd, fitnessWeight, compositionFlow]

private lemma hasDerivAt_characteristicTest_time {s η lam t x : ℝ} {g : ℝ → ℝ}
    (hs : s ≠ 0) (hg : ContDiff ℝ 1 g) (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun u => characteristicTest s η lam g (u, x))
      (-s * x * (1 - x) * deriv (fun y => characteristicTest s η lam g (t, y)) x +
        lam * fastSlowFitness η x * characteristicTest s η lam g (t, x)) t := by
  let H := characteristicTest s η lam g
  let h : ℝ → ℝ := fun y => H (t, y)
  have hh : ContDiff ℝ 1 h :=
    (contDiff_characteristicTest hg).comp (contDiff_const.prodMk contDiff_id)
  have hX := hasDerivAt_compositionFlow_time (s := s) (t := 0) hx
  have hW := hasDerivAt_fitnessWeight_time (s := s) (η := η) (lam := lam) (t := 0) hs hx
  rw [compositionFlow_zero_time] at hX
  rw [compositionFlow_zero_time, fitnessWeight_zero_time, mul_one] at hW
  have hg' : HasDerivAt h (deriv h x) (compositionFlow s 0 x) := by
    rw [compositionFlow_zero_time]
    exact (hh.differentiable one_ne_zero x).hasDerivAt
  have hcomp := (hg'.comp 0 hX).mul hW
  simp only [Function.comp_apply, compositionFlow_zero_time, fitnessWeight_zero_time,
    mul_one, mul_comm (deriv h x), mul_comm (h x)] at hcomp
  have heq : ∀ u : ℝ, H (t + u, x) = h (compositionFlow s u x) * fitnessWeight s η lam u x := by
    intro u
    dsimp only [H, h]
    rw [characteristicTest_eq hx, characteristicTest_eq (compositionFlow_mem hx),
      compositionFlow_cocycle hx, mul_right_comm, fitnessWeight_cocycle hx]
  have ht := hcomp.congr_of_eventuallyEq (Eventually.of_forall heq)
  have ht' : HasDerivAt (fun u => H (t + u, x))
      (-s * x * (1 - x) * deriv h x + lam * fastSlowFitness η x * h x) (t - t) := by
    rwa [sub_self]
  have he (u : ℝ) : t + (u - t) = u := by ring
  simpa only [he] using ht'.comp_sub_const t t

private lemma ae_mem_solution {s η lam : ℝ} {μ₀ : Measure ℝ} {μ : ℝ → Measure ℝ}
    (hsol : IsProtocellSolution s η lam μ₀ μ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ t, x ∈ Icc 0 1 :=
  ae_iff.mpr (hsol.2.1 t ht)

private lemma integrable_compact_solution {s η lam : ℝ} {μ₀ : Measure ℝ} {μ : ℝ → Measure ℝ}
    (hsol : IsProtocellSolution s η lam μ₀ μ) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : Integrable f (μ t) := by
  have := hsol.1 t ht
  have hi : IntegrableOn f (Icc 0 1) (μ t) := hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_solution hsol ht)] at hi

private lemma contDiff_partialTime {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => deriv (fun u => H (u, z.2)) z.1) := by
  have hd (z : ℝ × ℝ) :
      deriv (fun u => H (u, z.2)) z.1 = fderiv ℝ H z (1, 0) := by
    exact ((hH.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  simp_rw [hd]
  exact (hH.contDiff_fderiv_apply (m := 1) (by decide)).comp (contDiff_id.prodMk contDiff_const)

private lemma eventually_uniform_slope {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ x ∈ Icc (0 : ℝ) 1, u ≠ t →
      ‖slope (fun v => H (v, x)) t u - deriv (fun v => H (v, x)) t‖ ≤ ε := by
  let D : ℝ × ℝ → ℝ := fun z => deriv (fun v => H (v, z.2)) z.1
  have hc : Continuous D := (contDiff_partialTime hH).continuous
  have hcompact : IsCompact (Metric.closedBall t 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  let r := min 1 (δ / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hδ)
  filter_upwards [Metric.ball_mem_nhds t hr] with u hu
  have hu' : u ∈ Metric.closedBall t r :=
    Metric.ball_subset_closedBall hu
  have ht' : t ∈ Metric.closedBall t r := Metric.mem_closedBall_self hr.le
  intro x hx hne
  let F : ℝ → ℝ := fun v => H (v, x) - v * D (t, x)
  have hf (v : ℝ) : HasDerivAt F (D (v, x) - D (t, x)) v := by
    have hsl : ContDiff ℝ 2 (fun w : ℝ => H (w, x)) :=
      hH.comp (contDiff_id.prodMk contDiff_const)
    have hlin : HasDerivAt (fun w : ℝ => w * D (t, x)) (D (t, x)) v := by
      simpa using (hasDerivAt_id v).mul_const (D (t, x))
    exact ((hsl.differentiable (by decide) v).hasDerivAt).sub hlin
  have hb (v : ℝ) (hv : v ∈ Metric.closedBall t r) : ‖deriv F v‖ ≤ ε := by
    rw [(hf v).deriv, ← dist_eq_norm]
    have hv₁ : v ∈ Metric.closedBall t 1 :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hv
    have hdist : dist v t < δ := (Metric.mem_closedBall.mp hv).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ))
    exact (hclose (v, x) ⟨hv₁, hx⟩ (t, x)
      ⟨Metric.mem_closedBall_self zero_le_one, hx⟩ (by rwa [dist_prod_same_right])).le
  have hbound := (convex_closedBall t r).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (hf v).differentiableAt) hb ht' hu'
  have heq : slope (fun v => H (v, x)) t u - D (t, x) = (F u - F t) / (u - t) := by
    rw [slope_def_field]
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    dsimp only [F]
    ring
  rw [show deriv (fun v => H (v, x)) t = D (t, x) from rfl, heq, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr hbound

private lemma hasDerivWithinAt_moving_test {s η lam : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} {H : ℝ × ℝ → ℝ}
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hH : ContDiff ℝ 2 H)
    {t Q : ℝ} (ht : 0 ≤ t)
    (hQ : HasDerivWithinAt (fun u => ∫ x, H (t, x) ∂μ u) Q (Ici 0) t) :
    HasDerivWithinAt (fun u => ∫ x, H (u, x) ∂μ u)
      (Q + ∫ x, deriv (fun v => H (v, x)) t ∂μ t) (Ici 0) t := by
  let D : ℝ → ℝ := fun x => deriv (fun v => H (v, x)) t
  let F : Filter ℝ := 𝓝[Ici 0 \ {t}] t
  have hD : ContDiff ℝ 1 D :=
    (contDiff_partialTime hH).comp (contDiff_const.prodMk contDiff_id)
  have hDt : Tendsto (fun u => ∫ x, D x ∂μ u) F (𝓝 (∫ x, D x ∂μ t)) :=
    (hsol.2.2.2 D hD t ht).continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have hpart : Tendsto
      (fun u => ∫ x, slope (fun v => H (v, x)) t u - D x ∂μ u) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have huSlope := (eventually_uniform_slope hH t (half_pos hε)).filter_mono
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ) \ {t}))
    filter_upwards [huSlope, self_mem_nhdsWithin (s := Ici (0 : ℝ) \ {t}) (a := t)]
      with u huSlope hu
    have hu₀ : 0 ≤ u := hu.1
    have hut : u ≠ t := fun he => hu.2 (mem_singleton_iff.mpr he)
    have := hsol.1 u hu₀
    have hb := norm_integral_le_of_norm_le_const
      ((ae_mem_solution hsol hu₀).mono fun x hx => huSlope x hx hut)
    simp only [probReal_univ, mul_one] at hb
    rw [dist_zero_right]
    exact hb.trans_lt (half_lt_self hε)
  have hQ' := hasDerivWithinAt_iff_tendsto_slope.mp hQ
  have hall := (hQ'.add hpart).add hDt
  rw [add_zero] at hall
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine hall.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ) \ {t}) (a := t)] with u hu
  have hu₀ : 0 ≤ u := hu.1
  have hi (v : ℝ) : Integrable (fun x => H (v, x)) (μ u) :=
    integrable_compact_solution hsol hu₀
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hiD : Integrable D (μ u) := integrable_compact_solution hsol hu₀ hD.continuous.continuousOn
  simp only [slope_def_field]
  have hib : Integrable (fun x => (H (u, x) - H (t, x)) / (u - t)) (μ u) :=
    ((hi u).sub (hi t)).div_const _
  have he := integral_sub hib hiD
  rw [he, integral_div, integral_sub (hi u) (hi t)]
  ring

private lemma hasDerivWithinAt_backward_pairing {s η lam T u : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} {g : ℝ → ℝ} (hs : s ≠ 0) (hu : 0 ≤ u)
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hg : ContDiff ℝ 2 g) :
    HasDerivWithinAt (fun v => ∫ x, characteristicTest s η lam g (T - v, x) ∂μ v)
      (-(lam * ∫ x, fastSlowFitness η x ∂μ u) *
        (∫ x, characteristicTest s η lam g (T - u, x) ∂μ u)) (Ici 0) u := by
  let H : ℝ × ℝ → ℝ := fun z => characteristicTest s η lam g (T - z.1, z.2)
  let h : ℝ → ℝ := fun x => H (u, x)
  let m : ℝ := ∫ x, fastSlowFitness η x ∂μ u
  let D : ℝ → ℝ := fun x => deriv (fun v => H (v, x)) u
  let A : ℝ → ℝ := fun x => -s * x * (1 - x) * deriv h x +
    lam * (fastSlowFitness η x - m) * h x
  have hH : ContDiff ℝ 2 H := (contDiff_characteristicTest hg).comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hH₁ : ContDiff ℝ 1 H := hH.of_le (by decide)
  have hh : ContDiff ℝ 1 h := hH₁.comp (contDiff_const.prodMk contDiff_id)
  have htime (x : ℝ) (hx : x ∈ Icc 0 1) : D x =
      -(-s * x * (1 - x) * deriv h x + lam * fastSlowFitness η x * h x) := by
    have hd := hasDerivAt_characteristicTest_time (η := η) (lam := lam) (t := T - u)
      hs (hg.of_le (by decide)) hx
    have hc := hd.comp u ((hasDerivAt_id u).const_sub T)
    simpa [H, D, h, Function.comp_def] using hc.deriv
  have hcA : Continuous A := by
    have hfit : Continuous (fastSlowFitness η) :=
      continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
    exact (((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).mul
      hh.continuous_deriv_one).add
      ((continuous_const.mul (hfit.sub continuous_const)).mul hh.continuous)
  have hcD : Continuous D := by
    have hslice : Continuous (fun x : ℝ => (u, x)) := continuous_const.prodMk continuous_id
    have hd2 : Continuous (fun z : ℝ × ℝ => deriv (fun v => H (v, z.2)) z.1) :=
      (contDiff_partialTime hH).continuous
    have hh := hd2.comp hslice
    exact hh
  have hQ : HasDerivWithinAt (fun v => ∫ x, h x ∂μ v) (∫ x, A x ∂μ u) (Ici 0) u :=
    hsol.2.2.2 h hh u hu
  have hA : HasDerivWithinAt (fun v => ∫ x, H (v, x) ∂μ v)
      ((∫ x, A x ∂μ u) + ∫ x, D x ∂μ u) (Ici 0) u :=
    hasDerivWithinAt_moving_test hsol hH hu hQ
  have hEq : -(lam * m) * (∫ x, h x ∂μ u) = (∫ x, A x ∂μ u) + (∫ x, D x ∂μ u) := by
    rw [← integral_const_mul, ← integral_add
      (integrable_compact_solution hsol hu hcA.continuousOn)
      (integrable_compact_solution hsol hu hcD.continuousOn)]
    refine integral_congr_ae ((ae_mem_solution hsol hu).mono fun x hx => ?_)
    change -(lam * m) * h x = A x + D x
    rw [htime x hx]
    dsimp only [A]
    ring
  change HasDerivWithinAt (fun v => ∫ x, H (v, x) ∂μ v) (-(lam * m) * ∫ x, h x ∂μ u) _ _
  rw [hEq]
  exact hA

private lemma weighted_characteristics {s η lam T : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} {g : ℝ → ℝ} (hs : s ≠ 0) (hT : 0 ≤ T)
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hg : ContDiff ℝ 2 g) :
    (∫ x, g x ∂μ T) =
      (∫ x, fitnessWeight s η lam T x * g (compositionFlow s T x) ∂μ₀) /
        (∫ x, fitnessWeight s η lam T x ∂μ₀) := by
  let U : ℝ → ℝ := fun v => ∫ x, characteristicTest s η lam g (T - v, x) ∂μ v
  let V : ℝ → ℝ := fun v => ∫ x, characteristicTest s η lam (fun _ => 1) (T - v, x) ∂μ v
  let m : ℝ → ℝ := fun v => -(lam * ∫ x, fastSlowFitness η x ∂μ v)
  have hVpos (u : ℝ) (hu : 0 ≤ u) : 0 < V u := by
    have := hsol.1 u hu
    let f : ℝ → ℝ := fun x => characteristicTest s η lam (fun _ => 1) (T - u, x)
    have hp (x : ℝ) : 0 < f x := by
      dsimp only [f, characteristicTest]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (smoothDenom_pos _ _) _) (Real.exp_pos _))
        zero_lt_one
    have hc : Continuous f := (contDiff_characteristicTest (n := 1) contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)
    have hsupp : Function.support f = univ := Set.eq_univ_of_forall fun x => (hp x).ne'
    exact (integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
      (integrable_compact_solution hsol hu hc.continuousOn)).mpr (by simp [hsupp])
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun v => U v / V v) 0 (Icc 0 T) u := by
    have hU : HasDerivWithinAt U (m u * U u) (Ici 0) u :=
      hasDerivWithinAt_backward_pairing hs hu.1 hsol hg
    have hV : HasDerivWithinAt V (m u * V u) (Ici 0) u :=
      hasDerivWithinAt_backward_pairing hs hu.1 hsol contDiff_const
    apply HasDerivWithinAt.mono _ (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
    convert hU.div hV (hVpos u hu.1).ne' using 1
    ring
  have hsame : U T / V T = U 0 / V 0 := by
    have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hd (fun _ _ => by simp) (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb
  have hUT : U T = ∫ x, g x ∂μ T := by
    apply integral_congr_ae
    filter_upwards [ae_mem_solution hsol hT] with x hx
    rw [sub_self, characteristicTest_eq hx, compositionFlow_zero_time,
      fitnessWeight_zero_time, one_mul]
  have hVT : V T = 1 := by
    have := hsol.1 T hT
    apply integral_eq_const
    filter_upwards [ae_mem_solution hsol hT] with x hx
    simp [sub_self, characteristicTest_eq hx, fitnessWeight_zero_time]
  have hU0 : U 0 = ∫ x, fitnessWeight s η lam T x * g (compositionFlow s T x) ∂μ₀ := by
    dsimp only [U]
    rw [hsol.2.2.1, sub_zero]
    apply integral_congr_ae
    have h := ae_mem_solution hsol le_rfl
    rw [hsol.2.2.1] at h
    exact h.mono fun _ hx => characteristicTest_eq hx
  have hV0 : V 0 = ∫ x, fitnessWeight s η lam T x ∂μ₀ := by
    dsimp only [V]
    rw [hsol.2.2.1, sub_zero]
    apply integral_congr_ae
    have h := ae_mem_solution hsol le_rfl
    rw [hsol.2.2.1] at h
    exact h.mono fun _ hx => (characteristicTest_eq hx).trans (mul_one _)
  simpa only [hUT, hVT, hU0, hV0, div_one] using hsame

private lemma measurable_compositionFlow (s t : ℝ) : Measurable (compositionFlow s t) :=
  (measurable_const.mul measurable_id).div
    ((measurable_const.sub measurable_id).add (measurable_const.mul measurable_id))

private lemma continuousOn_fitnessWeight (s η lam t : ℝ) :
    ContinuousOn (fitnessWeight s η lam t) (Icc 0 1) := by
  have hc : Continuous (fun x => characteristicTest s η lam (fun _ => 1) (t, x)) :=
    (contDiff_characteristicTest (n := 1) contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)
  refine hc.continuousOn.congr fun x hx => ?_
  simpa only [mul_one] using (characteristicTest_eq (g := fun _ => 1) hx).symm

private lemma flowDenom_bounds {s t x : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x ∈ Icc 0 1) :
    Real.exp (-s * t) ≤ flowDenom s t x ∧ flowDenom s t x ≤ 1 := by
  have ha : Real.exp (-s * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)
  unfold flowDenom
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx.1]

private lemma compositionFlow_le {s t x : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x ∈ Icc 0 1) :
    compositionFlow s t x ≤ x := by
  rw [compositionFlow, div_le_iff₀ (flowDenom_pos hx)]
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_right (flowDenom_bounds hs ht hx).1 hx.1

private lemma fitnessWeight_bounds {s η lam t x : ℝ}
    (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hx : x ∈ Icc 0 1) :
    1 ≤ fitnessWeight s η lam t x ∧
      fitnessWeight s η lam t x ≤
        Real.exp (lam / s * η) / (Real.exp (-s * t)) ^ (lam / s * (1 - η)) := by
  let p := lam / s * (1 - η)
  let k := lam / s * η
  have hp : 0 ≤ p := mul_nonneg (div_nonneg hlam hs.le) (sub_nonneg.mpr hη.2.le)
  have hk : 0 ≤ k := mul_nonneg (div_nonneg hlam hs.le) hη.1
  have hD := flowDenom_pos (s := s) (t := t) hx
  have hb := flowDenom_bounds hs.le ht hx
  have hX := compositionFlow_le hs.le ht hx
  have hX₀ := (compositionFlow_mem (s := s) (t := t) hx).1
  change 1 ≤ flowDenom s t x ^ (-p) * Real.exp (k * (x - compositionFlow s t x)) ∧
    flowDenom s t x ^ (-p) * Real.exp (k * (x - compositionFlow s t x)) ≤
      Real.exp k / (Real.exp (-s * t)) ^ p
  rw [Real.rpow_neg hD.le]
  constructor
  · refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · apply one_le_inv₀ (Real.rpow_pos_of_pos hD p) |>.mpr
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hD.le hb.2 hp
    · exact Real.one_le_exp_iff.mpr (mul_nonneg hk (sub_nonneg.mpr hX))
  · rw [div_eq_inv_mul]
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (inv_nonneg.mpr (Real.rpow_nonneg (Real.exp_pos _).le _))
    · exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)
        (Real.rpow_le_rpow (Real.exp_pos _).le hb.1 hp)
    · apply Real.exp_le_exp.mpr
      have hb : x - compositionFlow s t x ≤ 1 := by linarith only [hx.2, hX₀]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hk

private lemma tendsto_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => Real.exp (-s * t)) atTop (𝓝[>] 0) :=
  Real.tendsto_exp_atBot_nhdsGT.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))

private lemma flowTail_eq {s t z : ℝ} {μ₀ : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1) (hz : z ∈ Ioo 0 1) :
    (μ₀.map (compositionFlow s t)) (Ici z) =
      μ₀ (Icc (1 - tailRadius (Real.exp (-s * t)) z) 1) := by
  rw [Measure.map_apply (measurable_compositionFlow s t) measurableSet_Ici]
  apply measure_congr
  filter_upwards [hμ] with x hx
  exact ⟨fun h => ⟨(compositionFlow_ge_iff hx hz).mp h, hx.2⟩,
    fun h => (compositionFlow_ge_iff hx hz).mpr h.1⟩

private lemma tendsto_flowTail {s θ L z : ℝ} {μ₀ : Measure ℝ}
    (hs : 0 < s) (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ)
      (𝓝[>] 0) (𝓝 L)) (hz : z ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ => (μ₀.map (compositionFlow s t)).real (Ici z) /
      (Real.exp (-s * t)) ^ θ) atTop (𝓝 (L * ((1 - z) / z) ^ θ)) := by
  refine ((tendsto_scaled_initial_tail hL hz).comp (tendsto_exp_neg_mul hs)).congr fun t => ?_
  rw [Measure.real, flowTail_eq hμ hz]
  rfl

private lemma tendsto_rpow_exp_neg_mul {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ q) atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
  rw [Real.zero_rpow hq.ne'] at h
  exact h.comp ((tendsto_exp_neg_mul hs).mono_right nhdsWithin_le_nhds)

private lemma tendsto_scaled_normalizer_strict {s η lam θ : ℝ} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hp : lam / s * (1 - η) < θ) :
    Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ (lam / s * (1 - η) - θ) *
      (∫ x, fitnessWeight s η lam t x ∂μ₀)) atTop atTop := by
  let p := lam / s * (1 - η)
  have hi (t : ℝ) : Integrable (fitnessWeight s η lam t) μ₀ := by
    have h := (continuousOn_fitnessWeight s η lam t).integrableOn_compact (μ := μ₀) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h
  have hpow : Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ (p - θ)) atTop atTop := by
    have hq : θ - p > 0 := sub_pos.mpr hp
    have hh : Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ (θ - p)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_exp_neg_mul hs hq,
        Eventually.of_forall fun t => Real.rpow_pos_of_pos (Real.exp_pos _) _⟩
    refine (tendsto_inv_nhdsGT_zero.comp hh).congr fun t => ?_
    simp only [Function.comp_apply, ← Real.rpow_neg (Real.exp_pos _).le, neg_sub]
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hb : 1 ≤ ∫ x, fitnessWeight s η lam t x ∂μ₀ := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) (hi t)
      (hμ.mono fun _ hx => (fitnessWeight_bounds hs hη hlam.le ht hx).1)
  exact le_mul_of_one_le_right (Real.rpow_nonneg (Real.exp_pos _).le _) hb

private lemma tendstoWeakly_dirac_zero_of_tail {s η lam : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} (hsol : IsProtocellSolution s η lam μ₀ μ)
    (htail : ∀ z ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t => (μ t).real (Ici z)) atTop (𝓝 0)) :
    TendstoWeakly μ (Measure.dirac (0 : ℝ)) := by
  intro g hg ⟨C, hC⟩
  rw [integral_dirac]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  let z := min (1 / 2) (δ / 2)
  have hz : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hδ), (min_le_left _ _).trans_lt (by norm_num)⟩
  have htend := (htail z hz).const_mul (2 * C)
  rw [mul_zero] at htend
  filter_upwards [eventually_ge_atTop (0 : ℝ), (tendsto_order.mp htend).2 _ (half_pos hε)]
    with t ht hsmall
  have := hsol.1 t ht
  have hi : Integrable g (μ t) := integrable_compact_solution hsol ht hg.continuousOn
  let B : ℝ → ℝ := (Ici z).indicator (fun _ => 2 * C)
  have he : ∀ᵐ x ∂μ t, ‖g x - g 0‖ ≤ ε / 2 + B x := by
    filter_upwards [ae_mem_solution hsol ht] with x hx
    by_cases hzx : z ≤ x
    · rw [show B x = 2 * C from indicator_of_mem hzx _]
      have hh : ‖g x - g 0‖ ≤ 2 * C := by
        simpa only [Real.norm_eq_abs, two_mul] using
          (abs_sub (g x) (g 0)).trans (add_le_add (hC x) (hC 0))
      linarith
    · rw [show B x = 0 from indicator_of_notMem hzx _, add_zero, ← dist_eq_norm]
      exact (hlocal (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact (lt_of_not_ge hzx).trans ((min_le_right _ _).trans_lt (half_lt_self hδ)))).le
  have hB : Integrable B (μ t) := (integrable_const _).indicator measurableSet_Ici
  have hle := norm_integral_le_of_norm_le ((integrable_const (ε / 2)).add hB) he
  have hBint : (∫ x, B x ∂μ t) = 2 * C * (μ t).real (Ici z) := by
    dsimp only [B]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add' (integrable_const _) hB, integral_const, probReal_univ, one_smul, hBint] at hle
  rw [dist_eq_norm]
  linarith

private lemma tendsto_solution_tail {s η lam θ L : ℝ} {μ₀ : Measure ℝ} {μ : ℝ → Measure ℝ}
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L))
    (hZ : Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ (lam / s * (1 - η) - θ) *
      (∫ x, fitnessWeight s η lam t x ∂μ₀)) atTop atTop)
    {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Tendsto (fun t => (μ t).real (Ici z)) atTop (𝓝 0) := by
  let b := z / 2
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hz.1, (half_lt_self hz.1).trans hz.2⟩
  let φ : ℝ → ℝ := fun x => Real.smoothTransition ((x - b) / b)
  have hφ : ContDiff ℝ 2 φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b)
  have hφ₀ (x : ℝ) (hx : x < b) : φ x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hb.1.le)
  have hφ₁ (x : ℝ) (hx : z ≤ x) : φ x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hb.1).mpr (by dsimp [b]; linarith))
  have hμ₀ := ae_mem_solution hsol (t := 0) le_rfl
  rw [hsol.2.2.1] at hμ₀
  have hi₀ : IsProbabilityMeasure μ₀ := hsol.2.2.1 ▸ hsol.1 0 le_rfl
  let p := lam / s * (1 - η)
  let c := Real.exp (lam / s * η)
  let a : ℝ → ℝ := fun t => Real.exp (-s * t)
  let Z : ℝ → ℝ := fun t => ∫ x, fitnessWeight s η lam t x ∂μ₀
  let M : ℝ → ℝ := fun t => (μ₀.map (compositionFlow s t)).real (Ici b)
  have hM := tendsto_flowTail hs hμ₀ hL hb
  have hB : Tendsto (fun t => c * (M t / a t ^ θ) / (a t ^ (p - θ) * Z t)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hZ
    have h := (hM.const_mul c).mul hinv
    rw [mul_zero] at h
    rw [show (fun t => c * (M t / a t ^ θ) / (a t ^ (p - θ) * Z t)) =
      (fun t => c * (M t / a t ^ θ) * (a t ^ (p - θ) * Z t)⁻¹) from
        funext fun t => div_eq_mul_inv _ _]
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hB
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have := hsol.1 t ht
  let W := fitnessWeight s η lam t
  let X := compositionFlow s t
  have hiW : Integrable W μ₀ := by
    have h := (continuousOn_fitnessWeight s η lam t).integrableOn_compact (μ := μ₀) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ₀] at h
  have hZ₁ : 1 ≤ Z t := by
    have hh := integral_mono_ae (integrable_const (1 : ℝ)) hiW
      (hμ₀.mono fun x hx => (fitnessWeight_bounds hs hη hlam.le ht hx).1)
    simpa only [integral_const, probReal_univ, one_smul] using hh
  have hZpos : 0 < Z t := zero_lt_one.trans_le hZ₁
  have hiφ : Integrable φ (μ t) := integrable_compact_solution hsol ht hφ.continuous.continuousOn
  have hlo : (μ t).real (Ici z) ≤ ∫ x, φ x ∂μ t := by
    have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator (μ := μ t) measurableSet_Ici)
      hiφ (fun x => show (Ici z).indicator (fun _ => (1 : ℝ)) x ≤ φ x by
        by_cases hx : x ∈ Ici z
        · rw [indicator_of_mem hx, hφ₁ x hx]
        · rw [indicator_of_notMem hx]
          exact Real.smoothTransition.nonneg _)
    simpa only [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
      using hmono
  have hiWF : Integrable (fun x => W x * φ (X x)) μ₀ := by
    have h := ((contDiff_characteristicTest (n := 2) hφ).continuous.comp
      (continuous_const.prodMk continuous_id) :
        Continuous (fun x => characteristicTest s η lam φ (t, x))).continuousOn.integrableOn_compact
          (μ := μ₀) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ₀] at h
    exact h.congr (hμ₀.mono fun x hx => characteristicTest_eq hx)
  let A : Set ℝ := X ⁻¹' Ici b
  have hA : MeasurableSet A := (measurable_compositionFlow s t) measurableSet_Ici
  have hhi : (∫ x, W x * φ (X x) ∂μ₀) ≤ (c / a t ^ p) * M t := by
    have hmono := integral_mono_ae hiWF ((integrable_const (c / a t ^ p)).indicator hA)
      (hμ₀.mono fun x hx => show W x * φ (X x) ≤ A.indicator (fun _ => c / a t ^ p) x by
        by_cases hmem : x ∈ A
        · rw [indicator_of_mem hmem]
          have hW := fitnessWeight_bounds hs hη hlam.le ht hx
          exact (mul_le_of_le_one_right (zero_le_one.trans hW.1)
            (Real.smoothTransition.le_one _)).trans hW.2
        · rw [indicator_of_notMem hmem, hφ₀ (X x) (lt_of_not_ge hmem), mul_zero])
    simpa only [integral_indicator hA, setIntegral_const, smul_eq_mul, M, Measure.real,
      Measure.map_apply (measurable_compositionFlow s t) measurableSet_Ici, mul_comm] using hmono
  refine hlo.trans ?_
  rw [weighted_characteristics hs.ne' ht hsol hφ]
  refine (div_le_div_of_nonneg_right hhi hZpos.le).trans_eq ?_
  have ha₀ : 0 < a t := Real.exp_pos _
  rw [Real.rpow_sub ha₀]
  have ha (q : ℝ) : a t ^ q ≠ 0 := (Real.rpow_pos_of_pos ha₀ _).ne'
  field_simp [ha, hZpos.ne']

private lemma integral_eq_integral_tail {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 1) {F K : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hd : ∀ z ∈ Ioo 0 1, HasDerivAt F (K z) z) (hK : IntegrableOn K (Ioo 0 1)) :
    (∫ x, F x - F 0 ∂ν) = ∫ z in Ioo (0 : ℝ) 1, K z * ν.real (Ici z) := by
  let m := volume.restrict (Ioo (0 : ℝ) 1)
  let S : Set (ℝ × ℝ) := {y | y.1 ≤ y.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let A : ℝ × ℝ → ℝ := fun y => K y.1
  have hA : Integrable A (m.prod ν) := hK.comp_fst ν
  let Ψ : ℝ × ℝ → ℝ := S.indicator A
  have hΨ : Integrable Ψ (m.prod ν) := hA.indicator hS
  have hx (x : ℝ) (hx : x ∈ Icc 0 1) :
      (∫ z, Ψ (z, x) ∂m) = F x - F 0 := by
    have he : (fun z => Ψ (z, x)) = (Iic x).indicator K := by
      ext z
      simp only [Ψ, indicator, S, mem_ofPred_eq, A, mem_Iic]
    rw [he, show m = volume.restrict (Ioo 0 1) from rfl, setIntegral_indicator measurableSet_Iic]
    have hset : Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 x \ {1} := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
      constructor
      · exact fun h => ⟨⟨h.2.1, h.1⟩, h.2.2.ne⟩
      · exact fun h => ⟨h.1.2, h.1.1, lt_of_le_of_ne (h.1.2.trans hx.2) h.2⟩
    have hI : IntervalIntegrable K volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
      exact hK.mono_set (Ioo_subset_Ioo_right hx.2)
    rw [inter_comm, hset, setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton 1)),
      ← intervalIntegral.integral_of_le hx.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hF.mono (Icc_subset_Icc_right hx.2)) (fun z hz => hd z (Ioo_subset_Ioo_right hx.2 hz)) hI
  have hz (z : ℝ) : (∫ x, Ψ (z, x) ∂ν) = K z * ν.real (Ici z) := by
    have he : (fun x => Ψ (z, x)) = (Ici z).indicator (fun _ => K z) := by
      ext x
      simp only [Ψ, indicator, S, mem_ofPred_eq, A, mem_Ici]
    rw [he, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  calc
    (∫ x, F x - F 0 ∂ν) = ∫ x, (∫ z, Ψ (z, x) ∂m) ∂ν :=
      integral_congr_ae (hν.mono fun x h => (hx x h).symm)
    _ = ∫ z, (∫ x, Ψ (z, x) ∂ν) ∂m := (integral_integral_swap (f := fun z x => Ψ (z, x)) hΨ).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hz)

private lemma integral_rpow_eq_integral_tail {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 1) {p : ℝ} (hp : 0 < p) :
    (∫ x, x ^ p ∂ν) = ∫ z in Ioo (0 : ℝ) 1, (p * z ^ (p - 1)) * ν.real (Ici z) := by
  have hK : IntegrableOn (fun z : ℝ => p * z ^ (p - 1)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
  simpa only [Real.zero_rpow hp.ne', sub_zero] using
    integral_eq_integral_tail hν (Real.continuous_rpow_const hp.le).continuousOn
      (fun z hz => Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')) hK

private lemma measurable_tail (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable (fun z : ℝ => ν.real (Ici z)) :=
  (show Antitone (fun z : ℝ => ν.real (Ici z)) from
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)).measurable

private lemma ae_mem_flow {μ₀ : Measure ℝ} (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1) (s t : ℝ) :
    ∀ᵐ x ∂μ₀.map (compositionFlow s t), x ∈ Icc 0 1 :=
  (ae_map_iff (measurable_compositionFlow s t).aemeasurable measurableSet_Icc).mpr
    (hμ.mono fun _ hx => compositionFlow_mem hx)

private lemma rpow_flow_le_scaled_weight {s η lam t x : ℝ}
    (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hx : x ∈ Icc 0 1) :
    (compositionFlow s t x) ^ (lam / s * (1 - η)) ≤
      (Real.exp (-s * t)) ^ (lam / s * (1 - η)) * fitnessWeight s η lam t x := by
  let p := lam / s * (1 - η)
  let k := lam / s * η
  let a := Real.exp (-s * t)
  let d := flowDenom s t x
  let X := compositionFlow s t x
  have hd : 0 < d := flowDenom_pos hx
  have ha : 0 < a := Real.exp_pos _
  have hp : 0 ≤ p := mul_nonneg (div_nonneg hlam hs.le) (sub_nonneg.mpr hη.2.le)
  have hk : 0 ≤ k := mul_nonneg (div_nonneg hlam hs.le) hη.1
  have hX : 0 ≤ X := (compositionFlow_mem (s := s) (t := t) hx).1
  have hle : X ≤ a / d := div_le_div_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 ha.le) hd.le
  change X ^ p ≤ a ^ p * (d ^ (-p) * Real.exp (k * (x - X)))
  rw [← mul_assoc, Real.rpow_neg hd.le, ← div_eq_mul_inv, ← Real.div_rpow ha.le hd.le]
  exact (Real.rpow_le_rpow hX hle hp).trans
    (le_mul_of_one_le_right (Real.rpow_nonneg (div_nonneg ha.le hd.le) _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hk (sub_nonneg.mpr (compositionFlow_le hs.le ht hx)))))

private lemma tendsto_truncated_flowTail {s θ L d e : ℝ} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hs : 0 < s) (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L))
    (hd : d ∈ Ioo 0 1) (he : e < 1) {K : ℝ → ℝ} (hK : Measurable K)
    (hc : ContinuousOn K (Icc d e)) :
    Tendsto (fun t => ∫ z in Icc d e, K z * (μ₀.map (compositionFlow s t)).real (Ici z) /
      (Real.exp (-s * t)) ^ θ) atTop
      (𝓝 (∫ z in Icc d e, K z * (L * ((1 - z) / z) ^ θ))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C : ℝ := L * ((1 - d) / d) ^ θ + 1
  have hTd := tendsto_flowTail hs hμ hL hd
  have hC : ∀ᶠ t in atTop, (μ₀.map (compositionFlow s t)).real (Ici d) /
      (Real.exp (-s * t)) ^ θ < C := (tendsto_order.mp hTd).2 _ (by dsimp [C]; linarith)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => max B 0 * max C 0)
  · exact Eventually.of_forall fun t =>
      have := (Measure.isProbabilityMeasure_map_iff
        (measurable_compositionFlow s t).aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ₀)
      ((hK.mul (measurable_tail _)).div_const _).aestronglyMeasurable
  · filter_upwards [hC] with t ht
    have := (Measure.isProbabilityMeasure_map_iff
      (measurable_compositionFlow s t).aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ₀)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
    have hz' : (μ₀.map (compositionFlow s t)).real (Ici z) /
        (Real.exp (-s * t)) ^ θ ≤ C := (div_le_div_of_nonneg_right
          (measureReal_mono (Ici_subset_Ici.mpr hz.1))
          (Real.rpow_nonneg (Real.exp_pos _).le _)).trans ht.le
    have hnonneg : 0 ≤ (μ₀.map (compositionFlow s t)).real (Ici z) /
        (Real.exp (-s * t)) ^ θ :=
      div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
    rw [mul_div_assoc, norm_mul, Real.norm_of_nonneg hnonneg]
    exact mul_le_mul ((hB z hz).trans (le_max_left _ _)) (hz'.trans (le_max_left _ _))
      (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)) (le_max_right _ _)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
    simp_rw [mul_div_assoc]
    exact (tendsto_flowTail hs hμ hL ⟨hd.1.trans_le hz.1, hz.2.trans_lt he⟩).const_mul (K z)

private lemma tendsto_normalizer_critical {s η lam p L : ℝ} {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hp : 0 < p) (hcrit : lam / s * (1 - η) = p) (hLpos : 0 < L)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ p) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => ∫ x, fitnessWeight s η lam t x ∂μ₀) atTop atTop := by
  let K : ℝ → ℝ := fun z => p * z ^ (p - 1)
  let C : ℝ := p * L * (1 / 2 : ℝ) ^ p
  have hC : 0 < C := mul_pos (mul_pos hp hLpos) (Real.rpow_pos_of_pos (by norm_num) _)
  have hK : Measurable K := measurable_const.mul (measurable_id.pow_const _)
  have hKi : IntegrableOn K (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
  apply Filter.tendsto_atTop.mpr
  intro M
  let d := (1 / 2 : ℝ) / Real.exp (max M 0 / C + 1)
  have hd₀ : 0 < d := div_pos (by norm_num) (Real.exp_pos _)
  have hd₁ : d < (1 / 2 : ℝ) := by
    apply div_lt_self (by norm_num)
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hd : d ∈ Ioo (0 : ℝ) 1 := ⟨hd₀, hd₁.trans (by norm_num)⟩
  have hcK : ContinuousOn K (Icc d (1 / 2)) := by
    intro z hz
    have hz' : 0 < z := hd₀.trans_le hz.1
    exact (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hz'.ne'))).continuousWithinAt
  have hconv := tendsto_truncated_flowTail hs hμ hL hd (by norm_num : (1 / 2 : ℝ) < 1) hK hcK
  have hsub : Icc d (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hz => ⟨hd₀.trans_le hz.1, hz.2.trans_lt (by norm_num)⟩
  have hlim : M < ∫ z in Icc d (1 / 2), K z * (L * ((1 - z) / z) ^ p) := by
    have hlo : ContinuousOn (fun z : ℝ => C * z⁻¹) (Icc d (1 / 2)) := by
      intro z hz
      exact (continuousAt_const.mul (continuousAt_inv₀ (hd₀.trans_le hz.1).ne')).continuousWithinAt
    have hhi : ContinuousOn (fun z : ℝ => K z * (L * ((1 - z) / z) ^ p)) (Icc d (1 / 2)) :=
      hcK.mul (continuousOn_const.mul
        (((continuousOn_const.sub continuousOn_id).div continuousOn_id
          (fun _ (hz : _ ∈ Icc d (1 / 2)) => (hd₀.trans_le hz.1).ne')).rpow_const
            (fun _ _ => Or.inr hp.le)))
    have hmono := integral_mono_ae (hlo.integrableOn_compact isCompact_Icc)
      (hhi.integrableOn_compact isCompact_Icc) (μ := volume.restrict (Icc d (1 / 2)))
      (show ∀ᵐ z ∂volume.restrict (Icc d (1 / 2 : ℝ)),
          C * z⁻¹ ≤ K z * (L * ((1 - z) / z) ^ p) from by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
        have hz' := hsub hz
        have heq : K z * (L * ((1 - z) / z) ^ p) =
            p * L * (1 - z) ^ p * z⁻¹ := by
          dsimp only [K]
          rw [Real.div_rpow (sub_nonneg.mpr hz'.2.le) hz'.1.le, Real.rpow_sub_one hz'.1.ne']
          field_simp [(Real.rpow_pos_of_pos hz'.1 p).ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num)
            (by linarith only [hz.2]) hp.le) (mul_nonneg hp.le hLpos.le)) (inv_nonneg.mpr hz'.1.le))
    refine lt_of_lt_of_le ?_ hmono
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd₁.le,
      integral_inv_of_pos hd₀ (by norm_num)]
    have heq : (1 / 2 : ℝ) / d = Real.exp (max M 0 / C + 1) := by
      dsimp only [d]
      rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num)]
    rw [heq, Real.log_exp, mul_add, mul_div_cancel₀ _ hC.ne', mul_one]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hC)
  filter_upwards [eventually_ge_atTop (0 : ℝ), (tendsto_order.mp hconv).1 M hlim] with t ht htrunc
  let ν := μ₀.map (compositionFlow s t)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_compositionFlow s t).aemeasurable).mpr inferInstance
  let a := Real.exp (-s * t)
  have ha : 0 < a ^ p := Real.rpow_pos_of_pos (Real.exp_pos _) _
  let J : ℝ → ℝ := fun z => K z * ν.real (Ici z) / a ^ p
  have hm : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] J := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    exact div_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hz.1.le _))
      ENNReal.toReal_nonneg) ha.le
  have hJi : IntegrableOn J (Ioo 0 1) := by
    refine ((hKi.mono' (hK.mul (measurable_tail ν)).aestronglyMeasurable ?_).div_const _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    have hKz : 0 ≤ K z := mul_nonneg hp.le (Real.rpow_nonneg hz.1.le _)
    have hνle : ν.real (Ici z) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    change ‖K z * ν.real (Ici z)‖ ≤ K z
    have hν₀ : 0 ≤ ν.real (Ici z) := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hKz hν₀)]
    exact mul_le_of_le_one_right hKz hνle
  have hcomp := setIntegral_mono_set hJi hm (Eventually.of_forall hsub)
  refine (htrunc.le.trans hcomp).trans ?_
  rw [show (∫ z in Ioo (0 : ℝ) 1, J z) =
      (∫ z in Ioo (0 : ℝ) 1, K z * ν.real (Ici z)) / a ^ p from integral_div _ _,
    ← integral_rpow_eq_integral_tail (ae_mem_flow hμ s t) hp,
    integral_map (measurable_compositionFlow s t).aemeasurable
      ((Real.continuous_rpow_const hp.le).aestronglyMeasurable)]
  apply (div_le_iff₀ ha).mpr
  rw [mul_comm, ← integral_const_mul]
  have hiW := (continuousOn_fitnessWeight s η lam t).integrableOn_compact (μ := μ₀) isCompact_Icc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hiW
  have hiX : Integrable (fun x => compositionFlow s t x ^ p) μ₀ :=
    (integrable_map_measure ((Real.continuous_rpow_const hp.le).aestronglyMeasurable)
      (measurable_compositionFlow s t).aemeasurable).mp (by
        have hi := (Real.continuous_rpow_const hp.le).continuousOn.integrableOn_compact
          (μ := ν) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_flow hμ s t)] at hi)
  apply integral_mono_ae hiX (hiW.const_mul _)
  filter_upwards [hμ] with x hx
  simpa only [hcrit] using rpow_flow_le_scaled_weight hs hη hlam.le ht hx

private lemma initial_tail_le_rpow {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] {θ L : ℝ}
    (hθ : 0 < θ) (hLpos : 0 < L)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L)) :
    ∃ C > 0, ∀ r > 0, (μ₀ (Icc (1 - r) 1)).toReal ≤ C * r ^ θ := by
  have h := (tendsto_order.mp hL).2 (L + 1) (by linarith)
  obtain ⟨d, hd, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp h
  let C := max (L + 1) (d ^ θ)⁻¹
  have hC : 0 < C := (show 0 < L + 1 by linarith).trans_le (le_max_left _ _)
  refine ⟨C, hC, fun r hr => ?_⟩
  by_cases hrd : r < d
  · exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hr _)).mp (hsub ⟨hr, hrd⟩)).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  · have h₁ : (μ₀ (Icc (1 - r) 1)).toReal ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    refine h₁.trans ?_
    calc
      1 = (d ^ θ)⁻¹ * d ^ θ := (inv_mul_cancel₀ (Real.rpow_pos_of_pos hd _).ne').symm
      _ ≤ C * r ^ θ := mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow hd.le (le_of_not_gt hrd) hθ.le) (Real.rpow_nonneg hd.le _) hC.le

private lemma flowTail_le_rpow {μ₀ : Measure ℝ} {s θ C t z : ℝ}
    (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1) (hθ : 0 < θ) (hC : 0 ≤ C)
    (hbound : ∀ r > 0, (μ₀ (Icc (1 - r) 1)).toReal ≤ C * r ^ θ)
    (hz : z ∈ Ioo 0 1) :
    (μ₀.map (compositionFlow s t)).real (Ici z) / (Real.exp (-s * t)) ^ θ ≤ C * z ^ (-θ) := by
  let a := Real.exp (-s * t)
  have ha : 0 < a := Real.exp_pos _
  have hz₁ := sub_pos.mpr hz.2
  have hD : 0 < z + a * (1 - z) := add_pos hz.1 (mul_pos ha hz₁)
  have hpos : 0 < tailRadius a z := mul_pos ha (div_pos hz₁ hD)
  have hrad : tailRadius a z ≤ a / z := by
    unfold tailRadius
    rw [show a / z = a * (1 / z) by rw [one_div, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hD hz.1).mpr (by
      nlinarith [mul_nonneg ha.le hz₁.le, sq_nonneg z])) ha.le
  rw [Measure.real, flowTail_eq hμ hz]
  change (μ₀ (Icc (1 - tailRadius a z) 1)).toReal / a ^ θ ≤ C * z ^ (-θ)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ha _)).mpr
  refine (hbound _ hpos).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hpos.le hrad hθ.le) hC).trans_eq ?_)
  rw [Real.div_rpow ha.le hz.1.le, Real.rpow_neg hz.1.le]
  ring

private lemma integrable_beta_kernel {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    IntegrableOn (fun z : ℝ => z ^ (r - 1) * (1 - z) ^ (θ - 1)) (Ioo 0 1) := by
  let I := Ioo (0 : ℝ) 1
  have hx : IntegrableOn (fun z : ℝ => z ^ (r - 1)) I :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hy : IntegrableOn (fun z : ℝ => (1 - z) ^ (θ - 1)) I := by
    change IntegrableOn (fun z : ℝ => (1 - z) ^ (θ - 1)) (Ioo 0 1)
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h := (intervalIntegral.intervalIntegrable_rpow' (r := θ - 1)
      (a := (0 : ℝ)) (b := 1) (by linarith)).comp_sub_left 1
    simpa only [sub_zero, sub_self] using h.symm
  have hm : Measurable (fun z : ℝ => z ^ (r - 1) * (1 - z) ^ (θ - 1)) :=
    (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)
  refine (hx.add hy).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
  have hz₀ : 0 < z := hz.1
  have hz₁ : 0 < 1 - z := sub_pos.mpr hz.2
  have hX : z ^ r ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hz₀.le hz.2.le hr.le
  have hY : (1 - z) ^ θ ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hz₁.le (sub_le_self _ hz₀.le) hθ.le
  have he : z ^ (r - 1) * (1 - z) ^ (θ - 1) =
      z ^ r * (1 - z) ^ (θ - 1) + z ^ (r - 1) * (1 - z) ^ θ := by
    rw [Real.rpow_sub_one hz₀.ne' r, Real.rpow_sub_one hz₁.ne' θ]
    field_simp [hz₀.ne', hz₁.ne']
    ring
  change ‖z ^ (r - 1) * (1 - z) ^ (θ - 1)‖ ≤ z ^ (r - 1) + (1 - z) ^ (θ - 1)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hz₁.le _)), he]
  exact add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hz₁.le (θ - 1)))
    (mul_le_of_le_one_right (Real.rpow_nonneg hz₀.le _) hY) |>.trans_eq (add_comm _ _)

private lemma tendsto_dirac_of_selection_le {s η lam θ : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hθ : 0 < θ) (hHolder : holderExponentNearOne μ₀ = θ)
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hsel : lam * (1 - η) ≤ s * θ) :
    TendstoWeakly μ (Measure.dirac (0 : ℝ)) := by
  obtain ⟨L, hLpos, hL⟩ := holderExponent_spec hθ hHolder
  have hμ₀ := ae_mem_solution hsol (t := 0) le_rfl
  rw [hsol.2.2.1] at hμ₀
  have : IsProbabilityMeasure μ₀ := hsol.2.2.1 ▸ hsol.1 0 le_rfl
  have hp : lam / s * (1 - η) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm θ]
    exact hsel
  have hZ : Tendsto (fun t : ℝ => (Real.exp (-s * t)) ^ (lam / s * (1 - η) - θ) *
      (∫ x, fitnessWeight s η lam t x ∂μ₀)) atTop atTop := by
    rcases hp.lt_or_eq with h | h
    · exact tendsto_scaled_normalizer_strict hμ₀ hs hη hlam h
    · simpa only [h, sub_self, Real.rpow_zero, one_mul] using
        tendsto_normalizer_critical hμ₀ hs hη hlam hθ h hLpos hL
  exact tendstoWeakly_dirac_zero_of_tail hsol fun _ hz =>
    tendsto_solution_tail hsol hs hη hlam hL hZ hz

private lemma hasDerivAt_limit_tail {θ L z : ℝ} (hz : z ∈ Ioo 0 1) :
    HasDerivAt (fun x => L * ((1 - x) / x) ^ θ)
      (-(L * θ * (z ^ (-θ - 1) * (1 - z) ^ (θ - 1)))) z := by
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  have hf := ((hasDerivAt_id z).const_sub (1 : ℝ)).rpow_const
    (p := θ) (Or.inl h₁.ne')
  have hg := (hasDerivAt_id z).rpow_const (p := -θ) (Or.inl h₀.ne')
  have hd := (hf.mul hg).const_mul L
  have he : (fun x => L * ((1 - x) / x) ^ θ) =ᶠ[𝓝 z]
      (fun x : ℝ => L * ((1 - x) ^ θ * x ^ (-θ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    rw [Real.div_rpow (sub_nonneg.mpr hx.2.le) hx.1.le, Real.rpow_neg hx.1.le, div_eq_mul_inv]
  have h := hd.congr_of_eventuallyEq he
  convert h using 1
  simp only [id_eq, one_mul]
  rw [Real.rpow_sub_one h₀.ne' (-θ), Real.rpow_sub_one h₁.ne' θ]
  field_simp [h₀.ne', h₁.ne']
  ring

private lemma tendsto_scaled_unweighted_pairing {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {s θ L p : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hL₀ : 0 < L) (hpθ : θ < p)
    (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L))
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    Tendsto (fun t => (∫ x, (compositionFlow s t x) ^ p * G (compositionFlow s t x) ∂μ₀) /
      (Real.exp (-s * t)) ^ θ) atTop
      (𝓝 (L * θ * ∫ z in Ioo (0 : ℝ) 1, z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * G z)) := by
  let F : ℝ → ℝ := fun z => z ^ p * G z
  let K : ℝ → ℝ := fun z => p * z ^ (p - 1) * G z + z ^ p * deriv G z
  let T : ℝ → ℝ := fun z => L * ((1 - z) / z) ^ θ
  let ν : ℝ → Measure ℝ := fun t => μ₀.map (compositionFlow s t)
  let a : ℝ → ℝ := fun t => Real.exp (-s * t)
  have hp : 0 < p := hθ.trans hpθ
  have hr : 0 < p - θ := sub_pos.mpr hpθ
  have hν (t : ℝ) : IsProbabilityMeasure (ν t) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_compositionFlow s t).aemeasurable).mpr
      inferInstance
  have hF : Continuous F := (Real.continuous_rpow_const hp.le).mul hG.continuous
  have hF₀ : F 0 = 0 := by simp [F, Real.zero_rpow hp.ne']
  have hd (z : ℝ) (hz : z ∈ Ioo 0 1) : HasDerivAt F (K z) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).mul
      ((hG.differentiable one_ne_zero z).hasDerivAt)
  have hKm : Measurable K :=
    ((measurable_const.mul (measurable_id.pow_const _)).mul hG.continuous.measurable).add
      ((measurable_id.pow_const _).mul hG.continuous_deriv_one.measurable)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuous_deriv_one.continuousOn
  let A := p * max B 0 + max D 0
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hp.le (le_max_right _ _)) (le_max_right _ _)
  have hKb (z : ℝ) (hz : z ∈ Ioo 0 1) : ‖K z‖ ≤ A * z ^ (p - 1) := by
    let U := z ^ (p - 1)
    have hU : 0 ≤ U := Real.rpow_nonneg hz.1.le _
    have he : z ^ p = U * z := ((eq_div_iff hz.1.ne').mp (Real.rpow_sub_one hz.1.ne' p)).symm
    have hb := (hB z (Ioo_subset_Icc_self hz)).trans (le_max_left B 0)
    have hd' := (hD z (Ioo_subset_Icc_self hz)).trans (le_max_left D 0)
    calc
      ‖K z‖ ≤ p * U * ‖G z‖ + U * z * ‖deriv G z‖ := by
        dsimp only [K]
        rw [he]
        simpa only [norm_mul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hz.1.le,
          Real.norm_of_nonneg hU] using
          norm_add_le (p * U * G z) (U * z * deriv G z)
      _ ≤ p * U * max B 0 + U * max D 0 := add_le_add
        (mul_le_mul_of_nonneg_left hb (mul_nonneg hp.le hU))
        (mul_le_mul ((mul_le_of_le_one_right hU hz.2.le)) hd' (norm_nonneg _) hU)
      _ = A * U := by dsimp only [A]; ring
  have hiK : IntegrableOn K (Ioo 0 1) := by
    have hi : IntegrableOn (fun z : ℝ => z ^ (p - 1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine (hi.const_mul A).mono' hKm.aestronglyMeasurable ?_
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hKb
  obtain ⟨C, hC, hbound⟩ := initial_tail_le_rpow hθ hL₀ hL
  let J : ℝ → ℝ → ℝ := fun t z => K z * (ν t).real (Ici z) / a t ^ θ
  let U : ℝ → ℝ := fun z => A * C * z ^ (p - θ - 1)
  have hiU : IntegrableOn U (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
  have hTb (t z : ℝ) (hz : z ∈ Ioo 0 1) : 0 ≤ (ν t).real (Ici z) / a t ^ θ ∧
      (ν t).real (Ici z) / a t ^ θ ≤ C * z ^ (-θ) :=
    ⟨div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _),
      flowTail_le_rpow hμ hθ hC.le hbound hz⟩
  have hJ (t z : ℝ) (hz : z ∈ Ioo 0 1) : ‖J t z‖ ≤ U z := by
    rw [show J t z = K z * ((ν t).real (Ici z) / a t ^ θ) from mul_div_assoc _ _ _,
      norm_mul, Real.norm_of_nonneg (hTb t z hz).1]
    refine (mul_le_mul (hKb z hz) (hTb t z hz).2 (hTb t z hz).1
      (mul_nonneg hA (Real.rpow_nonneg hz.1.le _))).trans_eq ?_
    dsimp only [U]
    rw [show p - θ - 1 = (p - 1) + (-θ) by ring, Real.rpow_add hz.1]
    ring
  have hzlim (z : ℝ) (hz : z ∈ Ioo 0 1) :
      Tendsto (fun t => J t z) atTop (𝓝 (K z * T z)) := by
    simp only [J, mul_div_assoc]
    exact (tendsto_flowTail hs hμ hL hz).const_mul (K z)
  have hjlim : Tendsto (fun t => ∫ z in Ioo (0 : ℝ) 1, J t z) atTop
      (𝓝 (∫ z in Ioo (0 : ℝ) 1, K z * T z)) := by
    refine tendsto_integral_filter_of_dominated_convergence U ?_ ?_ hiU ?_
    · exact Eventually.of_forall fun t =>
        have := hν t
        ((hKm.mul (measurable_tail (ν t))).div_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun t =>
        (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (hJ t)
    · exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hzlim
  have hleft (t : ℝ) : (∫ x, (compositionFlow s t x) ^ p * G (compositionFlow s t x) ∂μ₀) /
      a t ^ θ = ∫ z in Ioo (0 : ℝ) 1, J t z := by
    have := hν t
    have he := integral_eq_integral_tail (ae_mem_flow hμ s t) hF.continuousOn hd hiK
    rw [hF₀] at he
    simp only [sub_zero] at he
    rw [show (∫ z in Ioo (0 : ℝ) 1, J t z) =
        (∫ z in Ioo (0 : ℝ) 1, K z * (ν t).real (Ici z)) / a t ^ θ from integral_div _ _,
      ← he, integral_map (measurable_compositionFlow s t).aemeasurable
        hF.aestronglyMeasurable]
  let P : ℝ → ℝ := fun z => L * (z ^ (p - θ) * (1 - z) ^ θ * G z)
  let D₀ : ℝ → ℝ := fun z => L * θ * (z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * G z)
  have hPc : Continuous P := continuous_const.mul
    (((Real.continuous_rpow_const hr.le).mul
      ((Real.continuous_rpow_const hθ.le).comp (continuous_const.sub continuous_id))).mul
        hG.continuous)
  have hP₀ : P 0 = 0 := by simp [P, Real.zero_rpow hr.ne']
  have hP₁ : P 1 = 0 := by simp [P, Real.zero_rpow hθ.ne']
  have hPd (z : ℝ) (hz : z ∈ Ioo 0 1) : HasDerivAt P (K z * T z - D₀ z) z := by
    have he : P =ᶠ[𝓝 z] (F * T) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
      change L * (x ^ (p - θ) * (1 - x) ^ θ * G x) =
        (x ^ p * G x) * (L * ((1 - x) / x) ^ θ)
      rw [Real.div_rpow (sub_nonneg.mpr hx.2.le) hx.1.le, Real.rpow_sub hx.1]
      ring
    have H := ((hd z hz).mul (hasDerivAt_limit_tail (L := L) (θ := θ) hz)).congr_of_eventuallyEq he
    convert H using 1
    dsimp only [D₀, F]
    rw [show p - θ - 1 = p + (-θ - 1) by ring, Real.rpow_add hz.1]
    ring
  have hiKT : IntegrableOn (fun z => K z * T z) (Ioo 0 1) := by
    have hmT : Measurable T :=
      measurable_const.mul (((measurable_const.sub measurable_id).div measurable_id).pow_const _)
    refine hiU.mono' (hKm.mul hmT).aestronglyMeasurable ?_
    refine (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun z hz => ?_
    exact le_of_tendsto (hzlim z hz).norm (Eventually.of_forall fun t => hJ t z hz)
  have hiD : IntegrableOn D₀ (Ioo 0 1) :=
    ((integrable_beta_kernel hr hθ).mul_continuousOn_of_subset hG.continuous.continuousOn
      measurableSet_Ioo (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Ioo_subset_Icc_self).const_mul _
  have hright : (∫ z in Ioo (0 : ℝ) 1, K z * T z) = ∫ z in Ioo (0 : ℝ) 1, D₀ z := by
    have hi : IntervalIntegrable (fun z => K z * T z - D₀ z) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hiKT.sub hiD)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hPc.continuousOn hPd hi
    rw [hP₀, hP₁, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_sub hiKT hiD, sub_eq_zero] at h
    exact h
  rw [hright, show (∫ z in Ioo (0 : ℝ) 1, D₀ z) = _ from integral_const_mul _ _] at hjlim
  exact hjlim.congr fun t => (hleft t).symm

private lemma scaled_weight_error {s η lam ε : ℝ} (hs : 0 < s) (hη : η ∈ Ico 0 1)
    (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      let p := lam / s * (1 - η)
      let k := lam / s * η
      let a := Real.exp (-s * t)
      let X := compositionFlow s t x
      ‖a ^ p * fitnessWeight s η lam t x - X ^ p * Real.exp (k * (1 - X))‖ ≤
        ε * X ^ p + C * a ^ p := by
  let p := lam / s * (1 - η)
  let k := lam / s * η
  have hp : 0 < p := mul_pos (div_pos hlam hs) (sub_pos.mpr hη.2)
  have hk : 0 ≤ k := mul_nonneg (div_nonneg hlam.le hs.le) hη.1
  let f : ℝ → ℝ := fun x => x ^ (-p) * Real.exp (k * (x - 1))
  have hf : ContinuousAt f 1 := (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).mul
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).rexp)
  have hf₁ : f 1 = 1 := by simp [f]
  obtain ⟨δ₀, hδ₀, hsmall⟩ := Metric.continuousAt_iff.mp hf (ε / Real.exp k)
    (div_pos hε (Real.exp_pos _))
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  let C := 2 * (Real.exp k * (δ ^ p)⁻¹)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun t x hx => ?_⟩
  let a := Real.exp (-s * t)
  let X := compositionFlow s t x
  let W := fitnessWeight s η lam t x
  let d := flowDenom s t x
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 < d := flowDenom_pos hx
  have hX : X ∈ Icc 0 1 := compositionFlow_mem hx
  have hXp : 0 ≤ X ^ p := Real.rpow_nonneg hX.1 _
  have hE : Real.exp (k * (1 - X)) ≤ Real.exp k := Real.exp_le_exp.mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) hX.1) hk)
  have hF : Real.exp (k * (x - X)) ≤ Real.exp k := Real.exp_le_exp.mpr (by
    have hle : x - X ≤ 1 := sub_le_self x hX.1 |>.trans hx.2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hk)
  have hW : a ^ p * W = (a / d) ^ p * Real.exp (k * (x - X)) := by
    change a ^ p * (d ^ (-p) * Real.exp (k * (x - X))) = _
    rw [← mul_assoc, Real.rpow_neg hd.le, ← div_eq_mul_inv, Real.div_rpow ha.le hd.le]
  change ‖a ^ p * W - X ^ p * Real.exp (k * (1 - X))‖ ≤ ε * X ^ p + C * a ^ p
  by_cases hn : dist x 1 < δ
  · have hx₀ : 0 < x := by
      have hh : dist x 1 < 1 / 2 := hn.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hh
      linarith
    have hR : a ^ p * W = X ^ p * Real.exp (k * (1 - X)) * f x := by
      have heX : X = (a / d) * x := by
        change a * x / d = _
        ring
      calc
        a ^ p * W = (a / d) ^ p * Real.exp (k * (x - X)) := hW
        _ = _ := by
          rw [show k * (x - X) = k * (1 - X) + k * (x - 1) by ring, Real.exp_add]
          conv_rhs => arg 1; arg 1; rw [heX, Real.mul_rpow (div_nonneg ha.le hd.le) hx.1]
          dsimp only [f]
          rw [Real.rpow_neg hx.1]
          field_simp [(Real.rpow_pos_of_pos hx₀ p).ne']
    have hclose := hsmall (hn.trans_le (min_le_left _ _))
    rw [hf₁, dist_eq_norm] at hclose
    rw [hR, ← mul_sub_one, norm_mul,
      Real.norm_of_nonneg (mul_nonneg hXp (Real.exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_left hclose.le (mul_nonneg hXp (Real.exp_pos _).le)).trans ?_
    have H : Real.exp (k * (1 - X)) * (ε / Real.exp k) ≤ ε := by
      calc
        _ ≤ Real.exp k * (ε / Real.exp k) :=
          mul_le_mul_of_nonneg_right hE (div_nonneg hε.le (Real.exp_pos _).le)
        _ = ε := mul_div_cancel₀ _ (Real.exp_pos _).ne'
    rw [mul_assoc]
    calc
      _ ≤ X ^ p * ε := mul_le_mul_of_nonneg_left H hXp
      _ = ε * X ^ p := mul_comm _ _
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg ha.le _))
  · have hxδ : δ ≤ 1 - x := by
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] using le_of_not_gt hn
    have hdδ : δ ≤ d := hxδ.trans (le_add_of_nonneg_right (mul_nonneg ha.le hx.1))
    have hxA : X ≤ a / δ := by
      change a * x / d ≤ a / δ
      exact (div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 ha.le) hd.le).trans
        (div_le_div_of_nonneg_left ha.le hδ hdδ)
    have hb := Real.rpow_le_rpow (div_nonneg ha.le hd.le)
      (div_le_div_of_nonneg_left ha.le hδ hdδ) hp.le
    have hB := Real.rpow_le_rpow hX.1 hxA hp.le
    have hP := Real.rpow_nonneg (div_nonneg ha.le hδ.le) p
    have hhi := mul_le_mul hb hF (Real.exp_pos _).le hP
    have hlo := mul_le_mul hB hE (Real.exp_pos _).le hP
    rw [hW]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (div_nonneg ha.le hd.le) _) (Real.exp_pos _).le),
      Real.norm_of_nonneg (mul_nonneg hXp (Real.exp_pos _).le)]
    refine (add_le_add hhi hlo).trans ?_
    rw [Real.div_rpow ha.le hδ.le]
    calc
      _ = C * a ^ p := by dsimp only [C]; ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε.le hXp)

private lemma tendsto_scaled_weighted_pairing {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {s η lam θ L : ℝ} (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hθ : 0 < θ) (hL₀ : 0 < L) (hpθ : θ < lam / s * (1 - η))
    (hμ : ∀ᵐ x ∂μ₀, x ∈ Icc 0 1)
    (hL : Tendsto (fun r : ℝ => (μ₀ (Icc (1 - r) 1)).toReal / r ^ θ) (𝓝[>] 0) (𝓝 L))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Tendsto (fun t => (Real.exp (-s * t)) ^ (lam / s * (1 - η) - θ) *
      (∫ x, fitnessWeight s η lam t x * g (compositionFlow s t x) ∂μ₀)) atTop
      (𝓝 (L * θ * Real.exp (lam / s * η) *
        ∫ z in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ z * g z)) := by
  let p := lam / s * (1 - η)
  let k := lam / s * η
  let a : ℝ → ℝ := fun t => Real.exp (-s * t)
  let X := compositionFlow s
  let W := fitnessWeight s η lam
  let G : ℝ → ℝ := fun x => Real.exp (k * (1 - x)) * g x
  have hG : ContDiff ℝ 1 G :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).exp).mul hg
  have hp : 0 < p := hθ.trans hpθ
  let m : ℝ → ℝ := fun t => (∫ x, X t x ^ p ∂μ₀) / a t ^ θ
  have hm := tendsto_scaled_unweighted_pairing hs hθ hL₀ hpθ hμ hL (G := fun _ => 1)
    contDiff_const
  have hm' : Tendsto m atTop (𝓝 (L * θ *
      ∫ z in Ioo (0 : ℝ) 1, z ^ (p - θ - 1) * (1 - z) ^ (θ - 1))) := by
    simpa only [mul_one] using hm
  let N := L * θ * ∫ z in Ioo (0 : ℝ) 1, z ^ (p - θ - 1) * (1 - z) ^ (θ - 1)
  have hmB : ∀ᶠ t in atTop, m t < |N| + 1 :=
    (tendsto_order.mp hm').2 _ (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
  let A : ℝ → ℝ := fun t => a t ^ (p - θ) * (∫ x, W t x * g (X t x) ∂μ₀)
  let B : ℝ → ℝ := fun t => (∫ x, X t x ^ p * G (X t x) ∂μ₀) / a t ^ θ
  have ih (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) : Integrable f μ₀ := by
    have hh := hf.integrableOn_compact (μ := μ₀) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hh
  have hX (t : ℝ) : ContinuousOn (X t) (Icc 0 1) := by
    have hD : Continuous (flowDenom s t) :=
      (continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)
    exact (continuous_const.mul continuous_id).continuousOn.div hD.continuousOn
      (fun _ hx => (flowDenom_pos hx).ne')
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let d := max D 1
  have hd : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  have hE : Tendsto (fun t => A t - B t) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let e := ε / 2 / (d * (|N| + 1))
    have he : 0 < e := div_pos (half_pos hε) (by positivity)
    obtain ⟨C, hC, hbound⟩ := scaled_weight_error hs hη hlam he
    have hzero := (tendsto_rpow_exp_neg_mul hs (sub_pos.mpr hpθ)).const_mul (d * C)
    rw [mul_zero] at hzero
    filter_upwards [hmB, (tendsto_order.mp hzero).2 _ (half_pos hε)] with t hmt hsmall
    have hP : 0 < a t ^ θ := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hi₁ : Integrable (fun x => W t x * g (X t x)) μ₀ :=
      ih _ ((continuousOn_fitnessWeight s η lam t).mul
        (hg.continuous.continuousOn.comp (hX t) (fun _ hx => compositionFlow_mem hx)))
    have hi₂ : Integrable (fun x => X t x ^ p * G (X t x)) μ₀ :=
      ih _ (((Real.continuous_rpow_const hp.le).mul hG.continuous).continuousOn.comp
        (hX t) (fun _ hx => compositionFlow_mem hx))
    have hiX : Integrable (fun x => X t x ^ p) μ₀ :=
      ih _ ((Real.continuous_rpow_const hp.le).continuousOn.comp (hX t)
        (fun _ hx => compositionFlow_mem hx))
    let E : ℝ → ℝ := fun x => a t ^ p * (W t x * g (X t x)) - X t x ^ p * G (X t x)
    have hnorm : ‖∫ x, E x ∂μ₀‖ ≤ d * e * (∫ x, X t x ^ p ∂μ₀) + d * C * a t ^ p := by
      have hi : Integrable (fun x => (d * e) * X t x ^ p + d * C * a t ^ p) μ₀ :=
        (hiX.const_mul _).add (integrable_const _)
      have hn := norm_integral_le_of_norm_le hi (f := E) (hμ.mono fun x hx => by
        have hXx : X t x ∈ Icc 0 1 := compositionFlow_mem hx
        have hD' := (hD _ hXx).trans (le_max_left D 1)
        have heq : E x =
            (a t ^ p * W t x - X t x ^ p * Real.exp (k * (1 - X t x))) * g (X t x) := by
          dsimp only [E, G]
          ring
        rw [heq, norm_mul]
        calc
          _ ≤ (e * X t x ^ p + C * a t ^ p) * d :=
            mul_le_mul (hbound t x hx) hD' (norm_nonneg _) (by
              exact add_nonneg (mul_nonneg he.le (Real.rpow_nonneg hXx.1 _))
                (mul_nonneg hC (Real.rpow_nonneg (Real.exp_pos _).le _)))
          _ = _ := by ring)
      simpa only [integral_add ((hiX.const_mul (d * e))) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] using hn
    have hdiff : A t - B t = (∫ x, E x ∂μ₀) / a t ^ θ := by
      dsimp only [A, B, E]
      rw [Real.rpow_sub (show 0 < a t from Real.exp_pos _), integral_sub (hi₁.const_mul _) hi₂,
        integral_const_mul]
      ring
    rw [dist_zero_right, hdiff, norm_div, Real.norm_of_nonneg hP.le]
    have hscale : (d * e * (∫ x, X t x ^ p ∂μ₀) + d * C * a t ^ p) / a t ^ θ =
        d * e * m t + d * C * a t ^ (p - θ) := by
      dsimp only [m]
      rw [Real.rpow_sub (show 0 < a t from Real.exp_pos _)]
      ring
    refine (div_le_div_of_nonneg_right hnorm hP.le).trans_lt ?_
    rw [hscale]
    have hb : d * e * m t ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left hmt.le (mul_nonneg hd.le he.le)).trans_eq ?_
      have hz : |N| + 1 ≠ 0 := by positivity
      dsimp only [e]
      field_simp [hd.ne', hz]
    linarith
  have hB : Tendsto B atTop
      (𝓝 (L * θ * ∫ z in Ioo (0 : ℝ) 1, z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * G z)) :=
    tendsto_scaled_unweighted_pairing hs hθ hL₀ hpθ hμ hL hG
  have hh := hE.add hB
  have hpoint (z : ℝ) :
      z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * G z =
        Real.exp k * (protocellSteadyDensity s η lam θ z * g z) := by
    change z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * (Real.exp (k * (1 - z)) * g z) =
      Real.exp k * ((z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * Real.exp (-(lam * η * z / s))) * g z)
    rw [show k * (1 - z) = k + -(lam * η * z / s) by dsimp [k]; ring, Real.exp_add]
    ring
  have hint :
      (∫ z in Ioo (0 : ℝ) 1, z ^ (p - θ - 1) * (1 - z) ^ (θ - 1) * G z) =
        Real.exp k * ∫ z in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ z * g z := by
    simp only [hpoint]
    exact integral_const_mul (r := Real.exp k) _
  rw [zero_add, hint, ← mul_assoc] at hh
  exact hh.congr fun t => sub_add_cancel (A t) (B t)

private lemma steadyState_properties {s η lam θ : ℝ} (hθ : 0 < θ)
    (hp : θ < lam / s * (1 - η)) :
    0 < protocellNormalizingConst s η lam θ ∧
    IsProbabilityMeasure (protocellSteadyState s η lam θ) ∧
    (∀ᵐ x ∂protocellSteadyState s η lam θ, x ∈ Icc 0 1) ∧
    ∀ g : ℝ → ℝ, (∫ x, g x ∂protocellSteadyState s η lam θ) =
      (∫ x in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ x * g x) /
        protocellNormalizingConst s η lam θ := by
  let m := volume.restrict (Ioo (0 : ℝ) 1)
  let f := protocellSteadyDensity s η lam θ
  let Z := protocellNormalizingConst s η lam θ
  have hi : Integrable f m :=
    (integrable_beta_kernel (sub_pos.mpr hp) hθ).mul_continuousOn_of_subset
      (((continuous_const.mul continuous_id).div_const s).neg.rexp.continuousOn)
      measurableSet_Ioo (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Ioo_subset_Icc_self
  have hf (z : ℝ) (hz : z ∈ Ioo 0 1) : 0 < f z :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hz.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _))
      (Real.exp_pos _)
  have hpos : 0 < Z := by
    have he := ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    refine (integral_pos_iff_support_of_nonneg_ae (he.mono fun z hz => (hf z hz).le) hi).mpr ?_
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support f := fun z hz => (hf z hz).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp [Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
  have hfM : Measurable f := by
    have hsub : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    have hexp : Measurable (fun x : ℝ => -(lam * η * x / s)) :=
      ((measurable_const.mul measurable_id).div_const s).neg
    exact ((measurable_id.pow_const (lam / s * (1 - η) - θ - 1)).mul
      (hsub.pow_const (θ - 1))).mul (Real.continuous_exp.measurable.comp hexp)
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x / Z)
  have hw : Measurable w := (hfM.div_const Z).ennreal_ofReal
  have hν : protocellSteadyState s η lam θ = m.withDensity w := by
    rw [← withDensity_indicator (μ := volume) measurableSet_Ioo]
    classical
    unfold protocellSteadyState
    congr 1
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      simp [hx, w, f, Z]
    · rw [Set.indicator_of_notMem hx]
      simp [hx]
  have hn : 0 ≤ᵐ[m] fun x => f x / Z :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun z hz =>
      div_nonneg (hf z hz).le hpos.le
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [hν]
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z) hn, integral_div]
    exact (congrArg ENNReal.ofReal (div_self hpos.ne')).trans ENNReal.ofReal_one
  · rw [hν]
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun _ hz => Ioo_subset_Icc_self hz) |>.filter_mono
        (withDensity_absolutelyContinuous m w).ae_le
  · intro g
    rw [hν, integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (hn.mono fun z hz => ?_)
    change (w z).toReal • g z = f z * g z / Z
    rw [show (w z).toReal = f z / Z from ENNReal.toReal_ofReal hz, smul_eq_mul]
    ring

private lemma integral_diff_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 1) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (hC : ∀ x ∈ Icc (0 : ℝ) 1, dist (f x) (g x) ≤ C) :
    dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ C := by
  have hi (φ : ℝ → ℝ) (hc : Continuous φ) : Integrable φ ν := by
    have h := hc.continuousOn.integrableOn_compact (μ := ν)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hν] at h
  rw [dist_eq_norm, ← integral_sub (hi f hf) (hi g hg)]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (hν.mono fun x hx => (dist_eq_norm (f x) (g x)) ▸ hC x hx)

private lemma tendsto_steady_of_selection_lt {s η lam θ : ℝ} {μ₀ : Measure ℝ}
    {μ : ℝ → Measure ℝ} (hs : 0 < s) (hη : η ∈ Ico 0 1) (hlam : 0 < lam)
    (hθ : 0 < θ) (hHolder : holderExponentNearOne μ₀ = θ)
    (hsol : IsProtocellSolution s η lam μ₀ μ) (hsel : s * θ < lam * (1 - η)) :
    TendstoWeakly μ (protocellSteadyState s η lam θ) := by
  have hp : θ < lam / s * (1 - η) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hs, mul_comm θ]
    exact hsel
  obtain ⟨L, hL₀, hL⟩ := holderExponent_spec hθ hHolder
  have hμ₀ := ae_mem_solution hsol (t := 0) le_rfl
  rw [hsol.2.2.1] at hμ₀
  have : IsProbabilityMeasure μ₀ := hsol.2.2.1 ▸ hsol.1 0 le_rfl
  obtain ⟨hZ, hν, hνsupp, hνint⟩ := steadyState_properties hθ hp
  let Z := protocellNormalizingConst s η lam θ
  let ν := protocellSteadyState s η lam θ
  have hpair (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
      Tendsto (fun t => ∫ x, g x ∂μ t) atTop (𝓝 (∫ x, g x ∂ν)) := by
    let c := L * θ * Real.exp (lam / s * η)
    have hc : 0 < c := mul_pos (mul_pos hL₀ hθ) (Real.exp_pos _)
    have hg' : ContDiff ℝ 1 g := hg.of_le (by decide)
    have hF := tendsto_scaled_weighted_pairing hs hη hlam hθ hL₀ hp hμ₀ hL hg'
    have hD := tendsto_scaled_weighted_pairing hs hη hlam hθ hL₀ hp hμ₀ hL
      (g := fun _ => 1) contDiff_const
    simp only [mul_one] at hD
    have hh := hF.div hD (mul_pos hc hZ).ne'
    have hlim : (c * ∫ z in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ z * g z) /
        (c * Z) = ∫ z, g z ∂ν := by
      rw [hνint g, mul_div_mul_left _ _ hc.ne']
    have hlim' : (L * θ * Real.exp (lam / s * η) *
        ∫ z in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ z * g z) /
        (L * θ * Real.exp (lam / s * η) *
          ∫ z in Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ z) = ∫ z, g z ∂ν := hlim
    rw [hlim'] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply]
    rw [weighted_characteristics hs.ne' ht hsol hg, mul_div_mul_left _ _
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne']
  intro g hg _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let f : C(ℝ, ℝ) := ⟨g, hg⟩
  have hclosure := ContinuousMap.dense_setOfPred_contDiff f
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hclosure
  simp only [Prod.forall, mem_ofPred_eq, and_imp] at hclosure
  obtain ⟨w, hw, hclose⟩ :=
    hclosure (Icc (0 : ℝ) 1) (ε / 4) isCompact_Icc (by positivity)
  have hclose' (x : ℝ) (hx : x ∈ Icc 0 1) : dist (g x) (w x) ≤ ε / 4 := by
    rw [dist_comm]
    exact (hclose x hx).le
  have hconv := Metric.tendsto_nhds.mp (hpair w (hw.of_le (by simp))) (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hconv] with t ht h
  have := hsol.1 t ht
  have h1 := integral_diff_bound (ae_mem_solution hsol ht) hg w.continuous hclose'
  have h2 := integral_diff_bound hνsupp hg w.continuous hclose'
  calc
    _ ≤ dist (∫ x, g x ∂μ t) (∫ x, w x ∂μ t) +
        (dist (∫ x, w x ∂μ t) (∫ x, w x ∂ν) + dist (∫ x, w x ∂ν) (∫ x, g x ∂ν)) :=
      (dist_triangle _ (∫ x, w x ∂μ t) _).trans
        (add_le_add_right (dist_triangle _ (∫ x, w x ∂ν) _) _)
    _ < ε := by
      have h2' : dist (∫ x, w x ∂ν) (∫ x, g x ∂ν) ≤ ε / 4 :=
        (dist_comm _ _).le.trans h2
      linarith

/-- **Long-time behavior of the fast–slow protocell PDE.** Let `s > 0` be the within-cell
advantage of fast genes, `η ∈ [0, 1)` the complementarity parameter, `λ > 0` the relative
strength of between-protocell competition, and `θ > 0` the Hölder exponent of the initial
measure `μ₀` near the all-slow composition `x = 1`. For the weak measure-valued solution
`μ` of the protocell PDE starting from `μ₀`, as `t → ∞`:
- if `λ * (1 - η) ≤ s * θ`, then `μ t` converges weakly to the Dirac mass at `x = 0`
  (the all-fast composition): slow genes go extinct;
- if `s * θ < λ * (1 - η)`, then `μ t` converges weakly to the Beta-type steady density
  `Z̃⁻¹ x ^ ((λ / s) * (1 - η) - θ - 1) (1 - x) ^ (θ - 1) exp(-λ * η * x / s) dx`
  on `(0, 1)` (coexistence of both gene types within protocells).
Thus slow genes survive exactly when between-protocell selection exceeds the threshold
`λ* = s * θ / (1 - η)`.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109,
https://doi.org/10.1007/s11538-022-01062-y, Proposition 2.2 (from Theorems 2.1 and 2.2);
preprint arXiv:2109.09357 (2021), https://doi.org/10.48550/arXiv.2109.09357. The general
convergence theorems are Theorems 1.2 and 1.8 and Proposition 5.3 of D. B. Cooney and Y. Mori, in
the numbering of arXiv:2104.00392v3, published in Journal of Mathematical Biology 85 (2022),
article 12. -/
public theorem fastSlow_protocell_longTime {s η lam θ : ℝ}
    (μ₀ : Measure ℝ) (μ : ℝ → Measure ℝ)
    (hs : 0 < s) (hη : η ∈ Set.Ico (0 : ℝ) 1) (hlam : 0 < lam) (hθ : 0 < θ)
    (hHolder : holderExponentNearOne μ₀ = θ)
    (hsol : IsProtocellSolution s η lam μ₀ μ) :
    (lam * (1 - η) ≤ s * θ → TendstoWeakly μ (Measure.dirac (0 : ℝ))) ∧
    (s * θ < lam * (1 - η) → TendstoWeakly μ (protocellSteadyState s η lam θ))
    := by
  exact ⟨tendsto_dirac_of_selection_le hs hη hlam hθ hHolder hsol,
    tendsto_steady_of_selection_lt hs hη hlam hθ hHolder hsol⟩

end WantedExt.Biology.FastSlowProtocellWanted
