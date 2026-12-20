/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous-time decay of linked introgressed ancestry

A neutral allele `a`, introgressed at frequency `f₀`, sits `L` base pairs from a deleterious allele
with selection coefficient `s > 0`, and recombination occurs at rate `r` per base pair per
generation. The deleterious allele is fixed in the donor and absent from the recipient, so every
introgressed copy of `a` starts linked to it. While linked, the frequency of `a` decays at rate
`s`; once recombination has moved `a` onto a recipient background, it stays constant. The linkage
breaks at a random time `τ` with values in `[0, ∞]` and `P(τ > t) = exp (-(r * L * t))` for every
`t ≥ 0`: an exponential time of rate `r * L`, which is `∞` almost surely when `r * L = 0`. After
`T ≥ 0` generations the frequency is `f₀ * exp (-(s * min τ T))`, and its expectation follows by
Fubini's theorem from `exp (-(s * m)) = 1 - ∫ t in 0..m, s * exp (-(s * t))`.

## Main results

* `expected_frequency`: for `T ≥ 0` the expectation is
  $f_0\bigl(e^{-rLT}e^{-sT} + \int_0^T rL\,e^{-rLt}e^{-st}\,dt\bigr)$, which equals
  $f_0\,(rL + s\,e^{-T(rL+s)})/(rL + s)$, and it tends to $f_0\,rL/(rL + s)$ as $T \to \infty$.
  In a linear model chosen so that the source's formula for a segregating deleterious allele
  holds exactly, whose value after `T` generations is
  $f_0(1 - f_N + f_H) + (f_N - f_H) f_0\,e^{-s\min(\tau, T)}$, the expectation is
  $f_0\bigl(1 - f_N + f_H + (f_N - f_H)(rL + s\,e^{-T(rL+s)})/(rL + s)\bigr)$ for all real
  $f_N$ and $f_H$. The value is a frequency, between $f_0(1 - f_N + f_H)$ and $f_0$, when
  $0 \le f_H \le f_N \le 1$ and $0 \le f_0 \le 1$; when $f_H > f_N$ and $f_0 > 0$, it is at least
  $f_0$ and can exceed $1$.

## Why a linear model for a segregating deleterious allele

The source gives its formula for a segregating deleterious allele without a derivation. The
formula is exact in the linear model above, but in a per-copy reading it holds only to first
order, by the following computation, which is not a theorem of this file. Take $s > 0$,
$rL \ge 0$, $T \ge 0$ and $f_0, f_N, f_H \in [0, 1]$. Suppose each introgressed copy of `a` carries
the deleterious allele with probability $f_N$ and each recipient copy with probability $f_H$, and
every copy that carries it is reduced by the factor $e^{-s\min(\tau, T)}$ with a breaking time of
its own, independent of which allele it carries. With $h = s(1 - e^{-T(rL+s)})/(rL + s)$, the
expected factors of an introgressed and of a recipient copy are then $1 - f_N h$ and $1 - f_H h$,
so the frequency of `a` is $f_0(1 - f_N h)/(f_0(1 - f_N h) + (1 - f_0)(1 - f_H h))$. To first
order in $f_0$, which is small in the source (its Figure 7 starts from 2%), this is
$f_0(1 - f_N h)/(1 - f_H h)$, the value of `a` measured relative to the recipient copies; for large
$f_0$ that value is not a frequency and can exceed $1$. The source's formula,
$f_0(1 - (f_N - f_H)h)$, exceeds it by $f_0 f_H (f_N - f_H) h^2/(1 - f_H h)$, so unless $f_H = 0$ or
$f_H = f_N$ the two agree only to first order in $h$.

## References

* K. Harris and R. Nielsen, *The genetic cost of Neanderthal introgression*, Genetics 203 (2016),
  881–891, https://doi.org/10.1534/genetics.116.186890. Equations 1–2 give the two expressions.
  The paragraph after them reads the first term as the probability that the donor haplotype stays
  intact for `T` generations times the expected reduction by selection, the integrand as the
  probability that recombination breaks it up `t < T` generations after admixture times the
  reduction during those `t` generations, and the sum of the first term and the integral as the
  expected reduction in the frequency of `a`, marginalized over the time it stays linked to the
  deleterious allele. The next paragraph gives, in an unnumbered display and without a derivation,
  the formula for a deleterious allele at frequency $f_N$ in the donor and $f_H$ in the recipient.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryDecay

-- The selective loss accumulated over `m` units of linked time.
private theorem integral_loss (s m : ℝ) :
    ∫ t in (0 : ℝ)..m, s * Real.exp (-(s * t)) = 1 - Real.exp (-(s * m)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) m,
      HasDerivAt (fun t => -Real.exp (-(s * t))) (s * Real.exp (-(s * t))) t := by
    intro t _
    convert (((hasDerivAt_id t).const_mul (-s)).exp.const_mul (-1)) using 1
    · simp only [id_eq, neg_mul, one_mul]
    · simp only [id_eq, neg_mul, mul_one, mul_neg, one_mul, neg_neg, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t => s * Real.exp (-(s * t))).intervalIntegrable 0 m)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

-- For `0 < t < T`, a copy whose linkage breaks at `x` is still linked at `t` exactly when `t` is
-- less than its linked time `min x T`.
private theorem ofReal_lt_iff {x : ℝ≥0∞} {t T : ℝ} (ht : t ∈ Ioo 0 T) :
    ENNReal.ofReal t < x ↔ t < (min x (ENNReal.ofReal T)).toReal := by
  have hne : min x (ENNReal.ofReal T) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  rw [← ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hne, lt_min_iff,
    ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)]
  exact ⟨fun h => ⟨h, ht.2⟩, fun h => h.1⟩

-- The survival factor of a copy as one minus its loss, written over the fixed window `(0, T)`.
private theorem exp_linked_eq {s T : ℝ} (hT : 0 ≤ T) (x : ℝ≥0∞) :
    Real.exp (-(s * (min x (ENNReal.ofReal T)).toReal)) =
      1 - ∫ t in Ioo 0 T, if ENNReal.ofReal t < x then s * Real.exp (-(s * t)) else 0 := by
  set m := (min x (ENNReal.ofReal T)).toReal with hm
  have hmT : m ≤ T := by
    rw [hm]
    calc (min x (ENNReal.ofReal T)).toReal ≤ (ENNReal.ofReal T).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
      _ = T := ENNReal.toReal_ofReal hT
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hcongr : ∫ t in Ioo 0 T, (if ENNReal.ofReal t < x then s * Real.exp (-(s * t)) else 0) =
      ∫ t in Ioo 0 T, (Iio m).indicator (fun t => s * Real.exp (-(s * t))) t := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    simp only [indicator, mem_Iio, ofReal_lt_iff ht, hm]
  rw [hcongr, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hmT,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm0, integral_loss]
  ring

-- The expected survival factor of a copy whose linkage breaks at rate `ρ`, by Fubini's theorem.
private theorem integral_exp_linked {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ρ s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ)
    (hsurv : ∀ t : ℝ, 0 ≤ t → P.real {ω | ENNReal.ofReal t < τ ω} = Real.exp (-(ρ * t))) :
    ∫ ω, Real.exp (-(s * (min (τ ω) (ENNReal.ofReal T)).toReal)) ∂P =
      1 - ∫ t in (0 : ℝ)..T, s * Real.exp (-(s * t)) * Real.exp (-(ρ * t)) := by
  set F : Ω → ℝ → ℝ := fun ω t =>
    if ENNReal.ofReal t < τ ω then s * Real.exp (-(s * t)) else 0 with hF
  have hset : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 < τ p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hτ.comp measurable_fst)
  have hmeas : Measurable (Function.uncurry F) := by
    refine Measurable.ite hset ?_ measurable_const
    fun_prop
  have hbound : ∀ᵐ p ∂(P.prod (volume.restrict (Ioo 0 T))), ‖Function.uncurry F p‖ ≤ s := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas.norm measurable_const)).2
      (ae_of_all _ fun ω => ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Function.uncurry_apply_pair, hF]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc s * Real.exp (-(s * t)) ≤ s * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by nlinarith [ht.1])) hs.le
        _ = s := mul_one s
    · simpa using hs.le
  have hint : Integrable (Function.uncurry F) (P.prod (volume.restrict (Ioo 0 T))) :=
    Integrable.of_bound hmeas.aestronglyMeasurable s hbound
  have hpoint : ∀ ω, Real.exp (-(s * (min (τ ω) (ENNReal.ofReal T)).toReal)) =
      1 - ∫ t in Ioo 0 T, F ω t := fun ω => exp_linked_eq hT (τ ω)
  have hI : Integrable (fun ω => ∫ t in Ioo 0 T, F ω t) P := hint.integral_prod_left
  simp_rw [hpoint]
  rw [integral_sub (integrable_const 1) hI, integral_const, probReal_univ,
    one_smul, integral_integral_swap hint, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have hind : (fun ω => F ω t) =
      {ω | ENNReal.ofReal t < τ ω}.indicator (fun _ => s * Real.exp (-(s * t))) := by
    ext ω
    simp only [hF, indicator, mem_ofPred_eq]
  rw [hind, integral_indicator_const _ (measurableSet_lt measurable_const hτ), hsurv t ht.1.le,
    smul_eq_mul]
  ring

-- `(ρ + s) ∫_0^T e^{-(ρ + s) t} dt = 1 - e^{-(ρ + s) T}`.
private theorem mul_integral_exp (ρ s T : ℝ) :
    (ρ + s) * ∫ t in (0 : ℝ)..T, Real.exp (-((ρ + s) * t)) =
      1 - Real.exp (-((ρ + s) * T)) := by
  rw [← intervalIntegral.integral_const_mul, integral_loss]

/-- **Continuous-time decay of linked introgressed ancestry.** A neutral allele $a$, introgressed
at frequency $f_a(0)$, sits $L$ base pairs from a deleterious allele with selection coefficient
$s > 0$, and the recombination rate is $r$ per base pair per generation. At admixture the
deleterious allele is fixed in the donor and absent from the recipient, so every introgressed copy
of $a$ is linked to it. The linkage breaks at a random time $\tau$ with values in $[0, \infty]$,
defined on a probability space, with $P(\tau > t) = e^{-rLt}$ for every $t \ge 0$: an exponential
time of rate $rL$, equal to $\infty$ almost surely when $rL = 0$. While linked, the frequency of $a$
decays at rate $s$, and once recombination moves $a$ onto a recipient background it stays
constant, so after $T \ge 0$ generations it is $f_a(0)\,e^{-s\min(\tau, T)}$. Its expectation
$f_a(T)$ satisfies

$$f_a(T) = f_a(0)\left(e^{-rLT}e^{-sT} + \int_0^T rL\,e^{-rLt}e^{-st}\,dt\right)
= f_a(0)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s},$$

and $f_a(T) \to f_a(0)\,rL/(rL + s)$ as $T \to \infty$. Harris and Nielsen, *The genetic cost of
Neanderthal introgression*, Genetics 203 (2016), 881–891, give these two expressions (Equations
1–2), and in the paragraph after them read the sum of the two terms of Equation 1 as the expected
reduction in the frequency of $a$, marginalized over the time $a$ stays linked to the deleterious
allele.

If instead the deleterious allele has frequency $f_N$ in the donor and $f_H$ in the recipient
before admixture, Harris and Nielsen give the formula below without a derivation. In the linear
model used here, chosen so that the formula holds exactly, the model's value after $T$
generations is $f_a(0)(1 - f_N + f_H) + (f_N - f_H)\,f_a(0)\,e^{-s\min(\tau, T)}$: the term
$(f_N - f_H)\,f_a(0)$ decays as the linked frequency above, and the rest stays constant. For all
real $f_N$ and $f_H$, its expectation is

$$f_a(0)\left(1 - f_N + f_H + (f_N - f_H)\,\frac{rL + s\,e^{-T(rL+s)}}{rL + s}\right).$$

The value is a frequency only where it lies in $[0, 1]$. When $0 \le f_H \le f_N \le 1$ and
$0 \le f_a(0) \le 1$, it splits the initial frequency into a linked part $(f_N - f_H)\,f_a(0)$
and a free part, and it lies between $f_a(0)(1 - f_N + f_H)$ and $f_a(0)$. When $f_H > f_N$ and
$f_a(0) > 0$, the linked term is negative and the value is at least $f_a(0)$; it can exceed $1$,
so there it need not be a frequency. -/
theorem expected_frequency {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r L s : ℝ} (hs : 0 < s) (f₀ : ℝ) {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ)
    (hsurv : ∀ t : ℝ, 0 ≤ t → P.real {ω | ENNReal.ofReal t < τ ω} = Real.exp (-(r * L * t))) :
    -- The time the copy spends linked before generation `T`.
    let linked : ℝ → Ω → ℝ := fun T ω => (min (τ ω) (ENNReal.ofReal T)).toReal
    -- The expected frequency of `a` after `T` generations.
    let fa : ℝ → ℝ := fun T => ∫ ω, f₀ * Real.exp (-(s * linked T ω)) ∂P
    (∀ T, 0 ≤ T →
      fa T = f₀ * (Real.exp (-(r * L * T)) * Real.exp (-(s * T)) +
        ∫ t in (0 : ℝ)..T, r * L * Real.exp (-(r * L * t)) * Real.exp (-(s * t))) ∧
      fa T = f₀ * ((r * L + s * Real.exp (-(T * (r * L + s)))) / (r * L + s))) ∧
    Tendsto fa atTop (𝓝 (f₀ * (r * L / (r * L + s)))) ∧
    ∀ fN fH T : ℝ, 0 ≤ T →
      ∫ ω, f₀ * (1 - fN + fH) + (fN - fH) * (f₀ * Real.exp (-(s * linked T ω))) ∂P =
        f₀ * (1 - fN + fH +
          (fN - fH) * ((r * L + s * Real.exp (-(T * (r * L + s)))) / (r * L + s))) := by
  intro linked fa
  have hρ : 0 ≤ r * L := by
    have h := (hsurv 1 zero_le_one).symm.trans_le (measureReal_le_one (μ := P))
    rw [mul_one, Real.exp_le_one_iff] at h
    linarith
  have hpos : 0 < r * L + s := by linarith
  have hmeas : ∀ T, Measurable (linked T) := fun T => (hτ.min measurable_const).ennreal_toReal
  have hint : ∀ T, Integrable (fun ω => Real.exp (-(s * linked T ω))) P := by
    intro T
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hs.le ENNReal.toReal_nonneg
  -- Fubini's theorem, then the two integrals of `e^{-(rL + s) t}`.
  have hexp : ∀ T, 0 ≤ T → ∫ ω, Real.exp (-(s * linked T ω)) ∂P =
      1 - s * ∫ t in (0 : ℝ)..T, Real.exp (-((r * L + s) * t)) := by
    intro T hT
    rw [integral_exp_linked P hs hT hτ hsurv, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hsplit : ∀ T, 1 - s * ∫ t in (0 : ℝ)..T, Real.exp (-((r * L + s) * t)) =
      Real.exp (-(r * L * T)) * Real.exp (-(s * T)) +
        ∫ t in (0 : ℝ)..T, r * L * Real.exp (-(r * L * t)) * Real.exp (-(s * t)) := by
    intro T
    have h := mul_integral_exp (r * L) s T
    have hcongr : ∫ t in (0 : ℝ)..T, r * L * Real.exp (-(r * L * t)) * Real.exp (-(s * t)) =
        r * L * ∫ t in (0 : ℝ)..T, Real.exp (-((r * L + s) * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hcongr, ← Real.exp_add]
    have he : -(r * L * T) + -(s * T) = -((r * L + s) * T) := by ring
    rw [he]
    linarith
  have hclosed : ∀ T, 1 - s * ∫ t in (0 : ℝ)..T, Real.exp (-((r * L + s) * t)) =
      (r * L + s * Real.exp (-(T * (r * L + s)))) / (r * L + s) := by
    intro T
    have h := mul_integral_exp (r * L) s T
    have hI : ∫ t in (0 : ℝ)..T, Real.exp (-((r * L + s) * t)) =
        (1 - Real.exp (-((r * L + s) * T))) / (r * L + s) := by
      rw [eq_div_iff hpos.ne', mul_comm, h]
    rw [hI, mul_comm T]
    field_simp
    ring
  refine ⟨fun T hT => ⟨?_, ?_⟩, ?_, fun fN fH T hT => ?_⟩
  · simp only [fa]
    rw [integral_const_mul, hexp T hT, hsplit T]
  · simp only [fa]
    rw [integral_const_mul, hexp T hT, hclosed T]
  · have hlim : Tendsto (fun T => f₀ * ((r * L + s * Real.exp (-(T * (r * L + s)))) / (r * L + s)))
        atTop (𝓝 (f₀ * ((r * L + s * 0) / (r * L + s)))) := by
      have he : Tendsto (fun T => Real.exp (-(T * (r * L + s)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.add
        (tendsto_const_nhds.mul he)).div_const _))
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    simp only [fa]
    rw [integral_const_mul, hexp T hT, hclosed T]
  · rw [integral_add (integrable_const _) ((hint T).const_mul f₀ |>.const_mul (fN - fH)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hexp T hT, hclosed T]
    ring

end Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryDecay
