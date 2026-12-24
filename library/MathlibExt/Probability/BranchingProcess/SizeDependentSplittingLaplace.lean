/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace transform of the linear replication limit

Let `U` be an array of independent variables uniform on `[0, 1]` under a probability measure `μ`
and `0 < v ≤ 1`. The process `Z n = process (fun _ ↦ v) U 1 n` of
`MathlibExt.Probability.BranchingProcess.SizeDependentSplitting` is a Galton–Watson process
started from one individual, with offspring generating function `f y = (1 - v) y + v y ^ 2` and
mean `b = 1 + v`, and `W = linearLimit v U 1` is the almost sure limit of `Z n / b ^ n`. Its
Laplace transform `φ s = ∫ exp (-s W) dμ` solves `φ (b s) = f (φ s)` for `s ≥ 0` and has right
derivative `-1` at `0`, and every Laplace transform of a probability measure on `[0, ∞)` with
these two properties equals `φ` on `[0, ∞)`.

## Main statements

* `laplace_linearLimit`: the functional equation, the right derivative at `0` and the
  uniqueness.

## Implementation notes

The generating function `∫ x ^ Z n dμ = f^[n] x` (`integral_pow_process`) gives
`φₙ₊₁ (b s) = f (φₙ s)` for the Laplace transforms `φₙ` of `Z n / b ^ n`, and dominated
convergence turns this into the functional equation. The right derivative at `0` is
`-∫ W dμ = -1` (`integral_linearLimit`). For the uniqueness, `f` is `b`-Lipschitz on `[-1, 1]`,
so two solutions `φ` and `ψ` bounded by `1` satisfy
`|ψ s - φ s| ≤ b ^ n |ψ (s / b ^ n) - φ (s / b ^ n)|`, and the right side tends to `0` because
`ψ` and `φ` agree at `0` and have the same right derivative there.

## References

* [P. Chigansky, P. Jagers and F. C. Klebaner, *What can be observed in real time PCR and when
  does it show?* (§2, the paragraph after Eq. (4))][chigansky2018pcr]
-/

public section

namespace WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

/-! ### Laplace transforms of nonnegative random variables -/

-- For an integrable `X ≥ 0`, the Laplace transform `s ↦ ∫ exp (-s X)` has right derivative
-- `-∫ X` at `0`: the difference quotients `(exp (-s X) - 1) / s` are dominated by `X`.
private lemma hasDerivWithinAt_integral_exp {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {X : α → ℝ} (hX : Integrable X ρ) (h0 : ∀ᵐ a ∂ρ, 0 ≤ X a) :
    HasDerivWithinAt (fun s : ℝ => ∫ a, Real.exp (-s * X a) ∂ρ) (-∫ a, X a ∂ρ) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hm : ∀ s : ℝ, AEStronglyMeasurable (fun a => Real.exp (-s * X a)) ρ := fun s =>
    Real.continuous_exp.comp_aestronglyMeasurable (hX.aestronglyMeasurable.const_mul (-s))
  have hint : ∀ s : ℝ, 0 ≤ s → Integrable (fun a => Real.exp (-s * X a)) ρ := by
    intro s hs
    refine (MemLp.of_bound (p := 1) (hm s) 1 ?_).integrable le_rfl
    filter_upwards [h0] with a ha
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hslope : ∀ s : ℝ, 0 < s → slope (fun s : ℝ => ∫ a, Real.exp (-s * X a) ∂ρ) 0 s =
      ∫ a, (Real.exp (-s * X a) - 1) / s ∂ρ := by
    intro s hs
    rw [slope_def_field, integral_div, integral_sub (hint s hs.le) (integrable_const 1)]
    simp
  have hlim : Tendsto (fun s : ℝ => ∫ a, (Real.exp (-s * X a) - 1) / s ∂ρ) (𝓝[>] 0)
      (𝓝 (∫ a, -X a ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence X
      (Eventually.of_forall fun s => (show Continuous fun y : ℝ => (Real.exp (-s * y) - 1) / s by
        fun_prop).comp_aestronglyMeasurable hX.aestronglyMeasurable) ?_ hX ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [h0] with a ha
      have h1 : Real.exp (-s * X a) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : -s * X a + 1 ≤ Real.exp (-s * X a) := Real.add_one_le_exp _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_of_nonpos (by linarith)]
      linarith
    · refine ae_of_all _ fun a => ?_
      have hd : HasDerivAt (fun s : ℝ => Real.exp (-s * X a)) (-X a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (X a)).exp
      refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsGT_le_nhdsNE 0)).congr fun s => ?_
      simp [slope_def_field]
  rw [integral_neg] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => (hslope s hs).symm)

-- For `X ≥ 0` and `s ≥ 0`, the Laplace transform `∫ exp (-s X)` lies in `[-1, 1]`.
private lemma abs_integral_exp_le_one {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {X : α → ℝ} (h0 : ∀ᵐ a ∂ρ, 0 ≤ X a) {s : ℝ} (hs : 0 ≤ s) :
    |∫ a, Real.exp (-s * X a) ∂ρ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun a => Real.exp (-s * X a))
    (C := 1) (by
      filter_upwards [h0] with a ha
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-! ### Uniqueness for the functional equation -/

-- Two solutions of `φ ((1 + v) s) = (1 - v) φ s + v φ s ^ 2` on `[0, ∞)`, bounded by `1` in
-- absolute value there, with the same value and the same right derivative at `0` agree on
-- `[0, ∞)`: their distance at `s` is at most `(1 + v) ^ n` times their distance at
-- `s / (1 + v) ^ n`.
private lemma eq_of_functional_eq {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) {φ ψ : ℝ → ℝ} {d : ℝ}
    (hφ1 : ∀ s, 0 ≤ s → |φ s| ≤ 1) (hψ1 : ∀ s, 0 ≤ s → |ψ s| ≤ 1)
    (hφ : ∀ s, 0 ≤ s → φ ((1 + v) * s) = (1 - v) * φ s + v * φ s ^ 2)
    (hψ : ∀ s, 0 ≤ s → ψ ((1 + v) * s) = (1 - v) * ψ s + v * ψ s ^ 2)
    (hφd : HasDerivWithinAt φ d (Ici 0) 0) (hψd : HasDerivWithinAt ψ d (Ici 0) 0)
    (h0 : ψ 0 = φ 0) {s : ℝ} (hs : 0 ≤ s) : ψ s = φ s := by
  have hb : 1 < 1 + v := by linarith
  have hb0 : 0 < 1 + v := by linarith
  have hstep : ∀ t, 0 ≤ t → |ψ ((1 + v) * t) - φ ((1 + v) * t)| ≤ (1 + v) * |ψ t - φ t| := by
    intro t ht
    rw [hφ t ht, hψ t ht, show (1 - v) * ψ t + v * ψ t ^ 2 - ((1 - v) * φ t + v * φ t ^ 2) =
      (ψ t - φ t) * ((1 - v) + v * (ψ t + φ t)) by ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := abs_le.1 (hφ1 t ht)
    have h2 := abs_le.1 (hψ1 t ht)
    rw [abs_le]
    constructor <;> nlinarith
  have hiter : ∀ n : ℕ,
      |ψ s - φ s| ≤ (1 + v) ^ n * |ψ (s / (1 + v) ^ n) - φ (s / (1 + v) ^ n)| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have h := hstep (s / (1 + v) ^ (n + 1)) (by positivity)
      rw [show (1 + v) * (s / (1 + v) ^ (n + 1)) = s / (1 + v) ^ n by
        rw [pow_succ]; field_simp] at h
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  rcases hs.eq_or_lt with rfl | hs
  · exact h0
  have hslope : Tendsto (fun t => |ψ t - φ t| / t) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hψd
    have h2 := hasDerivWithinAt_iff_tendsto_slope.1 hφd
    rw [Ici_sdiff_left] at h1 h2
    have h3 := (h1.sub h2).abs
    rw [sub_self, abs_zero] at h3
    refine h3.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    rw [slope_def_field, slope_def_field, h0, sub_zero, ← sub_div,
      show ψ t - φ 0 - (φ t - φ 0) = ψ t - φ t by ring, abs_div, abs_of_pos ht]
  have hseq : Tendsto (fun n : ℕ => s / (1 + v) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb),
      Eventually.of_forall fun n => div_pos hs (pow_pos hb0 n)⟩
  have hle : |ψ s - φ s| / s ≤ 0 := by
    refine ge_of_tendsto' (hslope.comp hseq) fun n => ?_
    simp only [Function.comp_apply]
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hs, mul_comm]
    exact hiter n
  rw [div_le_iff₀ hs, zero_mul] at hle
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)

/-! ### The limit of the linear replication process -/

section LinearLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : ℕ → ℕ → Ω → ℝ}

-- The generating function `integral_pow_process` at a real point, from one individual.
private lemma integral_pow_process_one (hU : IsUniformArray U μ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (n : ℕ) (x : ℝ) :
    ∫ ω, x ^ process (fun _ => v) U 1 n ω ∂μ = (fun y => (1 - v) * y + v * y ^ 2)^[n] x := by
  have hc : Function.Semiconj ((↑) : ℝ → ℂ) (fun y => (1 - v) * y + v * y ^ 2)
      (fun y : ℂ => (1 - v) * y + v * y ^ 2) := fun y => by simp
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, hc.iterate_right n x]
  simpa using integral_pow_process hU hv 1 n x

-- The Laplace transform of `process (fun _ ↦ v) U 1 n / (1 + v) ^ n` is
-- `f^[n] (exp (-s / (1 + v) ^ n))` with `f y = (1 - v) y + v y ^ 2`.
private lemma integral_exp_scaled (hU : IsUniformArray U μ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (s : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (-s * ((process (fun _ => v) U 1 n ω : ℝ) / (1 + v) ^ n)) ∂μ =
      (fun y => (1 - v) * y + v * y ^ 2)^[n] (Real.exp (-s / (1 + v) ^ n)) := by
  rw [← integral_pow_process_one hU hv n]
  congr 1
  funext ω
  rw [← Real.exp_nat_mul]
  congr 1
  ring

-- For `s ≥ 0`, dominated convergence carries the almost sure convergence of the normalized
-- process to the Laplace transforms.
private lemma tendsto_integral_exp_scaled (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ =>
        ∫ ω, Real.exp (-s * ((process (fun _ => v) U 1 n ω : ℝ) / (1 + v) ^ n)) ∂μ)
      atTop (𝓝 (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => ?_) ?_
  · exact ((measurable_from_nat (f := fun k : ℕ => Real.exp (-s * ((k : ℝ) / (1 + v) ^ n)))).comp
      (measurable_process hU.measurable _ 1 n)).aestronglyMeasurable
  · have h : 0 ≤ (process (fun _ => v) U 1 n ω : ℝ) / (1 + v) ^ n := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  · filter_upwards [ae_tendsto_linearLimit hU hv0 hv1 1] with ω hω
    exact (Real.continuous_exp.tendsto _).comp (hω.const_mul (-s))

-- The functional equation, the limit of `φₙ₊₁ ((1 + v) s) = f (φₙ s)` for the Laplace
-- transforms `φₙ` of `process (fun _ ↦ v) U 1 n / (1 + v) ^ n`.
private lemma laplace_functional_eq (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-((1 + v) * s) * linearLimit v U 1 ω) ∂μ =
      (1 - v) * ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ +
        v * (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ 2 := by
  have hb : 0 < 1 + v := by linarith
  have hf : Continuous fun y : ℝ => (1 - v) * y + v * y ^ 2 := by fun_prop
  have h1 := (tendsto_integral_exp_scaled hU hv0 hv1 (mul_nonneg hb.le hs)).comp
    (tendsto_add_atTop_nat 1)
  have h2 := (hf.tendsto _).comp (tendsto_integral_exp_scaled hU hv0 hv1 hs)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [integral_exp_scaled hU ⟨hv0.le, hv1⟩, integral_exp_scaled hU ⟨hv0.le, hv1⟩,
    pow_succ' (1 + v) n, ← mul_neg, mul_div_mul_left _ _ hb.ne', Function.iterate_succ_apply']

-- The right derivative at `0` is `-∫ linearLimit v U 1 dμ = -1`.
private lemma hasDerivWithinAt_laplace (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    HasDerivWithinAt (fun s : ℝ => ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) (-1)
      (Ici 0) 0 := by
  have h := hasDerivWithinAt_integral_exp ((memLp_linearLimit hU hv0 hv1 1).integrable one_le_two)
    (linearLimit_nonneg hU hv0 hv1 1)
  rwa [integral_linearLimit hU hv0 hv1 1, Nat.cast_one] at h

end LinearLimit

/-- **Functional equation for the Laplace transform of the linear replication limit.** Let `U` be an
array of independent variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`,
and let `φ s = ∫ exp (-s linearLimit v U 1) dμ` be the Laplace transform of the limit started from
one individual. Then `φ ((1 + v) s) = (1 - v) φ s + v φ s ^ 2` for `s ≥ 0`, `φ` has right derivative
`-1` at `0`, and every Laplace transform `ψ s = ∫ exp (-s x) dν` of a probability measure `ν` on `ℝ`
with `ν (Iio 0) = 0` that satisfies the same equation for `s ≥ 0` and has right derivative `-1` at
`0` equals `φ` on `[0, ∞)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the paragraph
after Eq. (4), citing T. E. Harris, The Theory of Branching Processes, Theorem 8.2,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem laplace_linearLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (∀ s : ℝ, 0 ≤ s →
        ∫ ω, Real.exp (-((1 + v) * s) * linearLimit v U 1 ω) ∂μ =
          (1 - v) * ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ +
            v * (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ 2) ∧
      HasDerivWithinAt (fun s : ℝ => ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) (-1)
        (Ici 0) 0 ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Iio 0) = 0 →
        (∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-((1 + v) * s) * x) ∂ν =
          (1 - v) * ∫ x, Real.exp (-s * x) ∂ν + v * (∫ x, Real.exp (-s * x) ∂ν) ^ 2) →
        HasDerivWithinAt (fun s : ℝ => ∫ x, Real.exp (-s * x) ∂ν) (-1) (Ici 0) 0 →
        ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂ν = ∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ :=
  have hW0 : ∀ᵐ ω ∂μ, 0 ≤ linearLimit v U 1 ω := linearLimit_nonneg hU hv0 hv1 1
  ⟨laplace_functional_eq hU hv0 hv1, hasDerivWithinAt_laplace hU hv0 hv1,
    fun ν _ hν0 hψ hψd _ hs =>
      have hx0 : ∀ᵐ x ∂ν, 0 ≤ x :=
        ae_iff.2 (measure_mono_null (fun x (hx : ¬0 ≤ x) => mem_Iio.2 (not_le.1 hx)) hν0)
      eq_of_functional_eq hv0 hv1 (fun _ ht => abs_integral_exp_le_one hW0 ht)
        (fun _ ht => abs_integral_exp_le_one hx0 ht) (laplace_functional_eq hU hv0 hv1) hψ
        (hasDerivWithinAt_laplace hU hv0 hv1) hψd (by simp) hs⟩

end WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted
