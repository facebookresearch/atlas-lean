/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Statistics.MultipleTesting.MergingFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Merging p-values by generalized means

Vovk and Wang combine $K$ p-values $p_1, \dots, p_K$ through the Kolmogorov mean
$M_{\varphi,K}(p) = \psi\bigl((\varphi(p_1) + \dots + \varphi(p_K)) / K\bigr)$ of a continuous
and strictly monotone $\varphi : [0, 1] \to [-\infty, \infty]$ with inverse $\psi$ (Section 3,
Eq. (7)), and mostly through the power means $M_{r,K}$, $r \in [-\infty, \infty]$. For real
$r \ne 0$, $M_{r,K}$ is the Kolmogorov mean of $\varphi(u) = u^r$ (Section 3.2, Eq. (8)); the
geometric mean $M_{0,K}$ and the maximum $M_{\infty,K}$ and minimum $M_{-\infty,K}$ are defined on
their own (Section 3.2, after Eq. (8)). Their Theorem 2 (Section 3.2, Eq. (11)) bounds by
$\varepsilon$, for integrable $\varphi$, every $K \ge 2$, every $\varepsilon > 0$ and p-variables
with arbitrary dependence, the probability that the Kolmogorov mean is at most
$\psi\bigl(\frac{1}{\varepsilon} \int_0^\varepsilon \varphi\bigr)$. By their Proposition 3
(Section 3.2), for $r \in (-1, \infty]$ and every $K \ge 2$ the scaled power mean
$(r + 1)^{1/r} M_{r,K}$, read as $e\, M_{0,K}$ at $r = 0$ and as $M_{\infty,K}$ at $r = \infty$,
is a merging function; together, these functions form an asymptotically precise family.

## Main definitions

* `kolmogorovMean φ p`: the Kolmogorov mean, for any `φ : ℝ → EReal`; the sum and the quotient
  by `K` are taken in `EReal`, and the inverse of `φ` on `[0, 1]` is `Function.invFunOn`.
* `powerMean r p`: the power mean of order `r : EReal`, computed in `ℝ≥0∞` for real `r ≠ 0`,
  with the conventions of Eq. (8); the geometric mean at `r = 0`; and the maximum and the minimum
  at `r = ⊤` and `r = ⊥`.
* `powerMeanFactor r`: the constant $(r + 1)^{1/r}$, with $e$ at $r = 0$ and $1$ at $r = \infty$.

## Main results

* `measure_kolmogorovMean_le_le`: Theorem 2, for p-variables with values in `[0, 1]`, `K ≥ 1` and
  every `ε > 0` (the case `K = 1` is derived here).
* `isMergingFunction_iSup`: for `K ≥ 1`, the maximum `p ↦ max(p_1, …, p_K)` is a merging
  function.
* `isMergingFunction_powerMeanFactor_mul_powerMean`: the merging part of Proposition 3, for
  `r ∈ (-1, ∞]` and `K ≥ 1` (the case `K = 1` is derived here).
* `isAsymptoticallyPreciseFamily_powerMean_top`: Proposition 3 for `r = ∞`.
* `powerMean_coe_eq_kolmogorovMean`, `powerMean_zero_eq_kolmogorovMean`: for `K ≥ 1`, the power
  mean of real order `r ≠ 0` is the Kolmogorov mean of `u ↦ u^r` (with `0^r = ∞` for `r < 0`),
  and the geometric mean is the Kolmogorov mean of `u ↦ ln u` (with `ln 0 = -∞`).

Proposition 3 in full (for every `r ∈ (-1, ∞]`) and Propositions 4 and 5 are target statements of
`WantedExt.Probability.Statistics.GeneralizedMeanMergingWanted`.

## References

* [V. Vovk and R. Wang, *Combining p-values via averaging* (Section 3, Eqs. (7), (8) and (11),
  Theorem 2 and Proposition 3)][vovk2019combining].
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal NNReal

variable {K : ℕ}

section RealCase

variable {g : ℝ → ℝ} {ε : ℝ}

-- A function `g` that decreases strictly on `(0, 1)` lies below its average over `[0, ε]` at `ε`.
private theorem apply_lt_average (hg : StrictAntiOn g (Ioo 0 1))
    (hgi : IntegrableOn g (Icc 0 1)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    g ε < ε⁻¹ * ∫ u in (0)..ε, g u := by
  have hii : IntervalIntegrable g volume 0 ε := (hgi.mono_set (by
    rw [uIcc_of_le hε.1.le]; exact Icc_subset_Icc_right hε.2.le)).intervalIntegrable
  have hpos : 0 < ∫ u in (0)..ε, (g u - g ε) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hii.sub intervalIntegrable_const)
      (fun u hu => ?_) hε.1
    have := hg ⟨hu.1, hu.2.trans hε.2⟩ hε hu.2
    linarith
  rw [intervalIntegral.integral_sub hii intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hpos
  rw [lt_inv_mul_iff₀ hε.1]
  linarith

-- An upper bound on `g` over `(0, ε]` bounds its average over `[0, ε]`.
private theorem average_le (hgi : IntegrableOn g (Icc 0 1)) (hε : ε ∈ Ioo (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ u ∈ Ioc 0 ε, g u ≤ B) : ε⁻¹ * ∫ u in (0)..ε, g u ≤ B := by
  have hi : IntegrableOn g (Ioc 0 ε) :=
    hgi.mono_set fun u hu => ⟨hu.1.le, hu.2.trans hε.2.le⟩
  have h : ∫ u in (0)..ε, g u ≤ ∫ u in (0)..ε, B := by
    rw [intervalIntegral.integral_of_le hε.1.le, intervalIntegral.integral_of_le hε.1.le]
    exact setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ioc hB
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [inv_mul_le_iff₀ hε.1]
  linarith

-- The core of Theorem 2 of Vovk and Wang, for a real function `g` that decreases strictly on
-- `(0, 1)`: with `t = g ε` and `c` the average of `g` over `[0, ε]`, pointwise
-- `(c - t) 1{c ≤ (∑ g(U_k)) / K} ≤ (∑ (g(U_k) - t)⁺) / K`, and `𝔼 (g(U) - t)⁺ = ε (c - t)` for `U`
-- uniform; Markov's inequality then gives the bound, since `c > t`.
private theorem measure_average_le_le (hg : StrictAntiOn g (Ioo 0 1))
    (hgi : IntegrableOn g (Icc 0 1)) (hK : K ≠ 0) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Fin K → Ω → ℝ} (hU : ∀ k, HasLaw (U k) (volume.restrict (Icc (0 : ℝ) 1)) μ) :
    μ {ω | ε⁻¹ * ∫ u in (0)..ε, g u ≤ (∑ k, g (U k ω)) / K} ≤ ENNReal.ofReal ε := by
  set c := ε⁻¹ * ∫ u in (0)..ε, g u with hc
  set t := g ε with ht
  have hct : t < c := apply_lt_average hg hgi hε
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  set h : ℝ → ℝ := fun u => max (g u - t) 0 with hh
  have hhi : IntegrableOn h (Icc 0 1) :=
    (hgi.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  -- `h` agrees on `(0, 1)` with `g - t` on `(0, ε]` and with `0` beyond.
  have hint : ∫ u in Icc (0 : ℝ) 1, h u = ε * (c - t) := by
    have hii : IntervalIntegrable g volume 0 ε := (hgi.mono_set (by
      rw [uIcc_of_le hε.1.le]; exact Icc_subset_Icc_right hε.2.le)).intervalIntegrable
    rw [integral_Icc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := (Ioc 0 ε).indicator fun u => g u - t)
        fun u hu => ?_,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioo_right hε.2),
      ← intervalIntegral.integral_of_le hε.1.le,
      intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, hc, mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul]
    by_cases huε : u ≤ ε
    · rw [indicator_of_mem (show u ∈ Ioc 0 ε from ⟨hu.1, huε⟩)]
      refine max_eq_left (sub_nonneg.2 ?_)
      rcases huε.lt_or_eq with huε | rfl
      · exact (hg hu hε huε).le
      · exact le_rfl
    · rw [indicator_of_notMem (show u ∉ Ioc 0 ε from fun h' => huε h'.2)]
      exact max_eq_right (sub_nonpos.2 (hg hε hu (not_le.1 huε)).le)
  have hcomp (k : Fin K) : Integrable (fun ω => h (U k ω)) μ := (hU k).integrable_comp hhi
  set f : Ω → ℝ := fun ω => (∑ k, h (U k ω)) / K with hf
  have hf_nonneg : 0 ≤ᵐ[μ] f := ae_of_all _ fun ω =>
    div_nonneg (Finset.sum_nonneg fun k _ => le_max_right _ _) hKpos.le
  have hf_int : Integrable f μ := (integrable_finsetSum _ fun k _ => hcomp k).div_const _
  have hf_integral : ∫ ω, f ω ∂μ = ε * (c - t) := by
    rw [hf, integral_div, integral_finsetSum _ fun k _ => hcomp k]
    have hk (k : Fin K) : ∫ ω, h (U k ω) ∂μ = ∫ u in Icc (0 : ℝ) 1, h u :=
      (hU k).integral_comp hhi.aestronglyMeasurable
    simp_rw [hk]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hint]
    field_simp
  have hsub : {ω | c ≤ (∑ k, g (U k ω)) / K} ⊆ {ω | c - t ≤ f ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, hf] at hω ⊢
    have hsum : ∑ k, (g (U k ω) - t) ≤ ∑ k, h (U k ω) :=
      Finset.sum_le_sum fun k _ => le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hKpos] at hω ⊢
    nlinarith
  have hreal : μ.real {ω | c - t ≤ f ω} ≤ ε := by
    have h1 := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (c - t)
    rw [hf_integral] at h1
    nlinarith [sub_pos.2 hct]
  calc μ {ω | c ≤ (∑ k, g (U k ω)) / K} ≤ μ {ω | c - t ≤ f ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | c - t ≤ f ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hreal

end RealCase

/-- **Kolmogorov mean of p-values** (Vovk and Wang, Eq. (7)). Let $K \in \mathbb{N}$ and let
$\varphi : \mathbb{R} \to [-\infty, \infty]$. For $p = (p_1, \dots, p_K) \in [0, 1]^K$ (here
`Fin K → unitInterval`), the Kolmogorov mean of $p$ is
$M_{\varphi,K}(p) = \psi\bigl((\varphi(p_1) + \dots + \varphi(p_K)) / K\bigr)$. The sum and the
quotient are taken in $[-\infty, \infty]$, with $-\infty + \infty = -\infty$ and $y / 0 = 0$, and
$\psi$ is an inverse of $\varphi$ on $[0, 1]$: $\psi(y)$ is a point $u \in [0, 1]$ with
$\varphi(u) = y$ when there is one (chosen once and for all), and a fixed real number otherwise.

Source: introduced here, for the Kolmogorov mean of
[V. Vovk and R. Wang, *Combining p-values via averaging* (Section 3, Eq. (7))][vovk2019combining],
which is defined there for a continuous strictly monotonic $\varphi : [0, 1] \to [-\infty, \infty]$,
with $\psi$ its inverse on $\varphi([0, 1])$. -/
noncomputable def kolmogorovMean (φ : ℝ → EReal) (p : Fin K → I) : ℝ :=
  Function.invFunOn φ (Icc 0 1) ((∑ k, φ (p k)) / K)

section KolmogorovMean

variable {φ : ℝ → EReal} {ε : ℝ}

-- The values of `φ` on `[0, 1]` lie between `φ 0` and `φ 1`.
private theorem mem_uIcc_of_strictMonoOn (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : φ u ∈ uIcc (φ 0) (φ 1) := by
  rcases hφm with h | h
  · exact mem_uIcc_of_le (h.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1)
      (h.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2)
  · exact mem_uIcc_of_ge (h.antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2)
      (h.antitoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1)

-- By the intermediate value theorem, `φ` takes on `[0, 1]` every value between `φ 0` and `φ 1`.
private theorem uIcc_subset_image (hφc : ContinuousOn φ (Icc 0 1)) :
    uIcc (φ 0) (φ 1) ⊆ φ '' Icc 0 1 := by
  have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := φ)
    (by rwa [uIcc_of_le zero_le_one])
  rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h

-- For `K ≥ 1`, the mean of `K` values between `a` and `b` lies between `a` and `b`.
private theorem sum_div_mem_uIcc (hK : K ≠ 0) {a b : EReal} {x : Fin K → EReal}
    (hx : ∀ k, x k ∈ uIcc a b) : (∑ k, x k) / K ∈ uIcc a b := by
  have hK0 : (0 : EReal) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hc (y : EReal) : (∑ _k : Fin K, y) / K = y := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, EReal.nsmul_eq_mul, ← EReal.mul_div,
      EReal.mul_div_cancel (EReal.natCast_ne_bot K) (EReal.natCast_ne_top K) hK0.ne']
  refine ⟨?_, ?_⟩
  · calc a ⊓ b = (∑ _k : Fin K, a ⊓ b) / K := (hc _).symm
      _ ≤ (∑ k, x k) / K :=
        EReal.div_le_div_right_of_nonneg hK0.le (Finset.sum_le_sum fun k _ => (hx k).1)
  · calc (∑ k, x k) / K ≤ (∑ _k : Fin K, a ⊔ b) / K :=
        EReal.div_le_div_right_of_nonneg hK0.le (Finset.sum_le_sum fun k _ => (hx k).2)
      _ = a ⊔ b := hc _

-- The mean of the values of `φ` at the points of `[0, 1]` is a value of `φ` on `[0, 1]`.
private theorem sum_div_mem_image (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) (p : Fin K → I) :
    (∑ k, φ (p k)) / K ∈ φ '' Icc 0 1 :=
  uIcc_subset_image hφc (sum_div_mem_uIcc hK fun k => mem_uIcc_of_strictMonoOn hφm (p k).2)

-- The Kolmogorov mean lies in `[0, 1]`: a corollary of `Function.invFunOn_mem` and the
-- intermediate value theorem.
theorem kolmogorovMean_mem_Icc (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) (p : Fin K → I) :
    kolmogorovMean φ p ∈ Icc 0 1 :=
  Function.invFunOn_mem (sum_div_mem_image hφc hφm hK p)

-- `φ` maps the Kolmogorov mean to the mean of the values `φ(p_k)`: a corollary of
-- `Function.invFunOn_eq` and the intermediate value theorem.
theorem apply_kolmogorovMean (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) (p : Fin K → I) :
    φ (kolmogorovMean φ p) = (∑ k, φ (p k)) / K :=
  Function.invFunOn_eq (sum_div_mem_image hφc hφm hK p)

-- For increasing `φ`, `M_{φ,K}(p) ≤ y` exactly when the mean of the `φ(p_k)` is at most `φ(y)`.
theorem kolmogorovMean_le_iff_of_strictMonoOn (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hK : K ≠ 0) (p : Fin K → I) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : kolmogorovMean φ p ≤ y ↔ (∑ k, φ (p k)) / K ≤ φ y := by
  rw [← apply_kolmogorovMean hφc (Or.inl hφm) hK p]
  exact (hφm.le_iff_le (kolmogorovMean_mem_Icc hφc (Or.inl hφm) hK p) hy).symm

-- For decreasing `φ`, `M_{φ,K}(p) ≤ y` exactly when `φ(y)` is at most the mean of the `φ(p_k)`.
theorem kolmogorovMean_le_iff_of_strictAntiOn (hφc : ContinuousOn φ (Icc 0 1))
    (hφa : StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) (p : Fin K → I) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : kolmogorovMean φ p ≤ y ↔ φ y ≤ (∑ k, φ (p k)) / K := by
  rw [← apply_kolmogorovMean hφc (Or.inr hφa) hK p]
  exact (hφa.le_iff_ge hy (kolmogorovMean_mem_Icc hφc (Or.inr hφa) hK p)).symm

-- The Kolmogorov mean is increasing in each argument.
theorem monotone_kolmogorovMean (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) :
    Monotone (kolmogorovMean φ : (Fin K → I) → ℝ) := by
  intro p q hpq
  have hmem := kolmogorovMean_mem_Icc hφc hφm hK q
  have hK0 : (0 : EReal) ≤ K := by exact_mod_cast Nat.zero_le K
  rcases hφm with h | h
  · rw [kolmogorovMean_le_iff_of_strictMonoOn hφc h hK p hmem,
      apply_kolmogorovMean hφc (Or.inl h) hK q]
    exact EReal.div_le_div_right_of_nonneg hK0
      (Finset.sum_le_sum fun k _ => h.monotoneOn (p k).2 (q k).2 (hpq k))
  · rw [kolmogorovMean_le_iff_of_strictAntiOn hφc h hK p hmem,
      apply_kolmogorovMean hφc (Or.inr h) hK q]
    exact EReal.div_le_div_right_of_nonneg hK0
      (Finset.sum_le_sum fun k _ => h.antitoneOn (p k).2 (q k).2 (hpq k))

-- The Kolmogorov mean is measurable: its sublevel sets are those of the mean of the `φ(p_k)`.
theorem measurable_kolmogorovMean (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1)) (hK : K ≠ 0) :
    Measurable (kolmogorovMean φ : (Fin K → I) → ℝ) := by
  have hφ : Measurable fun u : I => φ u :=
    (hφc.comp_continuous continuous_subtype_val fun u => u.2).measurable
  have hsum : Measurable fun p : Fin K → I => ∑ k, φ (p k) :=
    Finset.measurable_sum _ fun k _ => hφ.comp (measurable_pi_apply k)
  have hmean : Measurable fun p : Fin K → I => (∑ k, φ (p k)) / K := by
    simpa only [div_eq_mul_inv] using hsum.mul_const _
  refine measurable_of_Iic fun y => ?_
  rcases lt_or_ge y 0 with hy0 | hy0
  · convert MeasurableSet.empty
    ext p
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hy0.trans_le (kolmogorovMean_mem_Icc hφc hφm hK p).1
  rcases le_or_gt 1 y with hy1 | hy1
  · convert MeasurableSet.univ
    ext p
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (kolmogorovMean_mem_Icc hφc hφm hK p).2.trans hy1
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy1.le⟩
  rcases hφm with h | h
  · have : kolmogorovMean φ ⁻¹' Iic y = {p : Fin K → I | (∑ k, φ (p k)) / K ≤ φ y} := by
      ext p
      exact kolmogorovMean_le_iff_of_strictMonoOn hφc h hK p hy
    rw [this]
    exact measurableSet_le hmean measurable_const
  · have : kolmogorovMean φ ⁻¹' Iic y = {p : Fin K → I | φ y ≤ (∑ k, φ (p k)) / K} := by
      ext p
      exact kolmogorovMean_le_iff_of_strictAntiOn hφc h hK p hy
    rw [this]
    exact measurableSet_le measurable_const hmean

end KolmogorovMean

section Theorem2

-- The proof of Theorem 2 here is not the source's, which works with quantiles (Lemma 1) and a
-- cited identity of robust risk aggregation (Appendix A, proof of Theorem 2w). For `φ` decreasing
-- on `(0, 1)`, uniform `U_1, …, U_K`, `t = φ(ε)` and `c` the average of `φ` over `[0, ε]`,
-- pointwise `(c - t) 1{c ≤ (φ(U_1) + ⋯ + φ(U_K)) / K} ≤ ((φ(U_1) - t)⁺ + ⋯ + (φ(U_K) - t)⁺) / K`,
-- the mean of `(φ(U_k) - t)⁺` is `ε (c - t)`, and `c > t`; Markov's inequality gives the bound
-- (`measure_average_le_le`). An increasing `φ` is handled through the negatives of its real
-- values. The bound passes from uniform marginals to p-variables through the merging function
-- equal to `ε` on the event and to `1` off it, and `IsMergingFunction.isValidPValue_comp`. For
-- `ε ≥ 1` the bound holds because a probability is at most `1`.

variable {φ : ℝ → EReal} {ε : ℝ}

-- A strictly monotone `φ` is finite on `(0, 1)`, where it equals its real values.
private theorem coe_toReal_apply (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ((φ u).toReal : EReal) = φ u := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  rcases hφm with h | h
  · exact EReal.coe_toReal (ne_top_of_lt (h hu' h1 hu.2)) (ne_bot_of_gt (h h0 hu' hu.1))
  · exact EReal.coe_toReal (ne_top_of_lt (h h0 hu' hu.1)) (ne_bot_of_gt (h hu' h1 hu.2))

private theorem strictMonoOn_toReal (hφm : StrictMonoOn φ (Icc 0 1)) :
    StrictMonoOn (fun u => (φ u).toReal) (Ioo 0 1) := by
  intro u hu v hv huv
  have h := hφm (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
  rwa [← coe_toReal_apply (Or.inl hφm) hu, ← coe_toReal_apply (Or.inl hφm) hv,
    EReal.coe_lt_coe_iff] at h

private theorem strictAntiOn_toReal (hφa : StrictAntiOn φ (Icc 0 1)) :
    StrictAntiOn (fun u => (φ u).toReal) (Ioo 0 1) := by
  intro u hu v hv huv
  have h := hφa (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
  rwa [← coe_toReal_apply (Or.inr hφa) hu, ← coe_toReal_apply (Or.inr hφa) hv,
    EReal.coe_lt_coe_iff] at h

-- At points of `(0, 1)^K`, the mean of the values of `φ` is the real mean of its real values.
private theorem sum_div_eq_coe (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    {p : Fin K → I} (hp : ∀ k, (p k : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (∑ k, φ (p k)) / K = (((∑ k, (φ (p k)).toReal) / K : ℝ) : EReal) := by
  have h : (((∑ k, (φ (p k)).toReal : ℝ)) : EReal) = ∑ k, φ (p k) := by
    rw [← Real.coe_toERealAddHom, map_sum]
    exact Finset.sum_congr rfl fun k _ => coe_toReal_apply hφm (hp k)
  rw [EReal.coe_div, h, EReal.coe_natCast]

-- The average of `φ` over `[0, ε]` is a value of `φ` on `[0, 1]`.
private theorem coe_average_mem_image (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    (hφi : IntegrableOn (fun u => (φ u).toReal) (Icc 0 1)) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal) ∈ φ '' Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hεI : ε ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hε
  have hu (u : ℝ) (hu : u ∈ Ioc 0 ε) : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hε.2.le⟩
  have hu' (u : ℝ) (hu : u ∈ Ioc 0 ε) : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hε.2⟩
  have hfin (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : φ u ≠ ⊥ ∧ φ u ≠ ⊤ := by
    rw [← coe_toReal_apply hφm hu]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  refine uIcc_subset_image hφc ?_
  rcases hφm with h | h
  · have hneg : StrictAntiOn (fun u => -(φ u).toReal) (Ioo 0 1) :=
      fun u hu v hv huv => neg_lt_neg (strictMonoOn_toReal h hu hv huv)
    have hlt := apply_lt_average hneg hφi.neg hε
    rw [intervalIntegral.integral_neg, mul_neg, neg_lt_neg_iff] at hlt
    refine mem_uIcc_of_le ?_ ?_
    · by_cases hb : φ 0 = ⊥
      · rw [hb]
        exact bot_le
      have ht : φ 0 ≠ ⊤ := ne_top_of_lt (h h0 hεI hε.1)
      rw [← EReal.coe_toReal ht hb, EReal.coe_le_coe_iff]
      have hle := average_le (g := fun u => -(φ u).toReal) hφi.neg hε (B := -(φ 0).toReal)
        fun u hu₀ => neg_le_neg
        (EReal.toReal_le_toReal (h.monotoneOn h0 (hu u hu₀) hu₀.1.le) hb (hfin u (hu' u hu₀)).2)
      rwa [intervalIntegral.integral_neg, mul_neg, neg_le_neg_iff] at hle
    · calc ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal) ≤ ((φ ε).toReal : EReal) :=
            EReal.coe_le_coe_iff.2 hlt.le
        _ = φ ε := coe_toReal_apply (Or.inl h) hε
        _ ≤ φ 1 := h.monotoneOn hεI h1 hε.2.le
  · have hlt := apply_lt_average (strictAntiOn_toReal h) hφi hε
    refine mem_uIcc_of_ge ?_ ?_
    · calc φ 1 ≤ φ ε := h.antitoneOn hεI h1 hε.2.le
        _ = ((φ ε).toReal : EReal) := (coe_toReal_apply (Or.inr h) hε).symm
        _ ≤ ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hlt.le
    · by_cases ht : φ 0 = ⊤
      · rw [ht]
        exact le_top
      have hb : φ 0 ≠ ⊥ := ne_bot_of_gt (h h0 hεI hε.1)
      rw [← EReal.coe_toReal ht hb, EReal.coe_le_coe_iff]
      exact average_le hφi hε fun u hu₀ =>
        EReal.toReal_le_toReal (h.antitoneOn h0 (hu u hu₀) hu₀.1.le) (hfin u (hu' u hu₀)).1 ht

-- Theorem 2 of Vovk and Wang for random variables `U_1, …, U_K`, each uniform on `[0, 1]`,
-- for `ε ∈ (0, 1)`. Almost surely every `U_k` lies in `(0, 1)`, where `φ` is finite, so the event
-- is that of the real-valued core `measure_average_le_le`, for the real values of `φ` (decreasing
-- `φ`) or their negatives (increasing `φ`).
private theorem measure_kolmogorovMean_le_le_of_hasLaw (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    (hφi : IntegrableOn (fun u => (φ u).toReal) (Icc 0 1)) (hK : K ≠ 0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Fin K → Ω → I}
    (hU : ∀ k, HasLaw (fun ω => (U k ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) μ) :
    μ {ω | kolmogorovMean φ (fun k => U k ω) ≤
      Function.invFunOn φ (Icc 0 1) ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal)} ≤
      ENNReal.ofReal ε := by
  set c : ℝ := ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal with hc
  have hcm := coe_average_mem_image hφc hφm hφi hε
  have hx : Function.invFunOn φ (Icc 0 1) (c : EReal) ∈ Icc (0 : ℝ) 1 :=
    Function.invFunOn_mem hcm
  have hφx : φ (Function.invFunOn φ (Icc 0 1) (c : EReal)) = c := Function.invFunOn_eq hcm
  have hae : ∀ᵐ ω ∂μ, ∀ k, (U k ω : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    refine ((hU k).ae_iff (p := fun u : ℝ => u ∈ Ioo (0 : ℝ) 1)
      (measurableSet_setOfPred.1 measurableSet_Ioo)).2 ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with u h0 h1 hu
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
  rcases hφm with h | h
  · have hneg : StrictAntiOn (fun u => -(φ u).toReal) (Ioo 0 1) :=
      fun u hu v hv huv => neg_lt_neg (strictMonoOn_toReal h hu hv huv)
    have hset : {ω | kolmogorovMean φ (fun k => U k ω) ≤
        Function.invFunOn φ (Icc 0 1) (c : EReal)} =ᵐ[μ]
        {ω | ε⁻¹ * ∫ u in (0)..ε, -(φ u).toReal ≤ (∑ k, -(φ (U k ω)).toReal) / K} := by
      filter_upwards [hae] with ω hω
      rw [kolmogorovMean_le_iff_of_strictMonoOn hφc h hK _ hx, hφx, sum_div_eq_coe (Or.inl h) hω,
        EReal.coe_le_coe_iff, intervalIntegral.integral_neg, mul_neg, Finset.sum_neg_distrib,
        neg_div, neg_le_neg_iff]
    rw [measure_congr hset]
    exact measure_average_le_le hneg hφi.neg hK hε hU
  · have hset : {ω | kolmogorovMean φ (fun k => U k ω) ≤
        Function.invFunOn φ (Icc 0 1) (c : EReal)} =ᵐ[μ]
        {ω | ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal ≤ (∑ k, (φ (U k ω)).toReal) / K} := by
      filter_upwards [hae] with ω hω
      rw [kolmogorovMean_le_iff_of_strictAntiOn hφc h hK _ hx, hφx, sum_div_eq_coe (Or.inr h) hω,
        EReal.coe_le_coe_iff]
    rw [measure_congr hset]
    exact measure_average_le_le (strictAntiOn_toReal h) hφi hK hε hU

-- A bound on `ℙ((U_1, …, U_K) ∈ S)` over all random variables `U_k`, each uniform on `[0, 1]`,
-- holds for p-variables too when `S` is a measurable lower set: `p ↦ ε` on `S` and `1` off `S`
-- is then a merging function.
private theorem measure_mem_le_of_isLowerSet {S : Set (Fin K → I)} (hS : IsLowerSet S)
    (hSm : MeasurableSet S) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hU : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U : Fin K → Ω → I),
      (∀ k, HasLaw (fun ω => (U k ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) μ) →
        μ {ω | (fun k => U k ω) ∈ S} ≤ ENNReal.ofReal ε)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Fin K → Ω → I}
    (hPm : ∀ k, AEMeasurable (P k) μ) (hP : ∀ k, IsValidPValue μ fun ω => (P k ω : ℝ)) :
    μ {ω | (fun k => P k ω) ∈ S} ≤ ENNReal.ofReal ε := by
  classical
  let F : (Fin K → I) → ℝ := fun p => if p ∈ S then ε else 1
  have hF : IsMergingFunction F := by
    refine ⟨fun p q hpq => ?_, Measurable.ite hSm measurable_const measurable_const,
      fun p => ?_, fun Ω _ μ _ U hU' t ht => ?_⟩
    · by_cases hq : q ∈ S
      · simp only [F, ite_eq_left hq, ite_eq_left (hS hpq hq), le_rfl]
      · simp only [F, ite_eq_right hq]
        split_ifs <;> linarith
    · simp only [F]
      split_ifs <;> linarith
    · rcases lt_or_ge t ε with htε | htε
      · have he : {ω | F (fun k => U k ω) ≤ t} = ∅ := by
          ext ω
          simp only [F, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          split_ifs <;> linarith [ht.2]
        rw [he, measure_empty]
        exact zero_le
      rcases ht.2.lt_or_eq with ht1 | rfl
      · have he : {ω | F (fun k => U k ω) ≤ t} = {ω | (fun k => U k ω) ∈ S} := by
          ext ω
          simp only [F, mem_ofPred_eq]
          split_ifs with hω
          · simp only [hω, htε]
          · simp only [hω, iff_false, not_le]
            exact ht1
        rw [he]
        exact (hU Ω μ U hU').trans (ENNReal.ofReal_le_ofReal htε)
      · rw [ENNReal.ofReal_one]
        exact prob_le_one
  refine (measure_mono fun ω hω => ?_).trans (hF.isValidPValue_comp hPm hP ε ⟨hε₀, hε₁⟩)
  simp only [mem_ofPred_eq, F] at hω ⊢
  rw [ite_eq_left hω]

/-- **Generalized-mean merging of p-variables** (Vovk and Wang, Theorem 2). Let
$\varphi : \mathbb{R} \to [-\infty, \infty]$ be continuous and strictly monotone (increasing or
decreasing) on $[0, 1]$, and integrable on $[0, 1]$: $\int_0^1 |\varphi(u)|\,du < \infty$, with
infinite values of $\varphi$ read as $0$. Let $\psi$ be the inverse of $\varphi$ on $[0, 1]$, a
fixed real number at the values that $\varphi$ does not take on $[0, 1]$, and let
$M_{\varphi,K}(p) = \psi\bigl((\varphi(p_1) + \dots + \varphi(p_K)) / K\bigr)$ be the Kolmogorov
mean, with $-\infty + \infty = -\infty$. Let $K \ge 1$, let $\varepsilon > 0$, and let
$P_1, \dots, P_K : \Omega \to [0, 1]$ be p-variables on one probability space $(\Omega, \mu)$,
with arbitrary dependence: each $P_k$ is almost everywhere measurable and
$\mu(P_k \le t) \le t$ for every $t \in [0, 1]$. Then

$$\mu\Bigl(M_{\varphi,K}(P_1, \dots, P_K) \le
\psi\Bigl(\frac{1}{\varepsilon} \int_0^\varepsilon \varphi(u)\,du\Bigr)\Bigr) \le \varepsilon,$$

where the integral is that of $u \mapsto \varphi(u)$ with infinite values read as $0$, itself read
as $0$ when that function is not integrable on $[0, \varepsilon]$.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Theorem 2, Eq. (11))][vovk2019combining], which states it for $K \ge 2$; the case
$K = 1$ is derived here. -/
theorem measure_kolmogorovMean_le_le (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    (hφi : IntegrableOn (fun u => (φ u).toReal) (Icc 0 1)) (hK : K ≠ 0) (hε₀ : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Fin K → Ω → I} (hPm : ∀ k, AEMeasurable (P k) μ)
    (hP : ∀ k, IsValidPValue μ fun ω => (P k ω : ℝ)) :
    μ {ω | kolmogorovMean φ (fun k => P k ω) ≤
      Function.invFunOn φ (Icc 0 1) ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal)} ≤
      ENNReal.ofReal ε := by
  rcases lt_or_ge ε 1 with hε₁ | hε₁
  · exact measure_mem_le_of_isLowerSet
      (fun p q hpq hq => (monotone_kolmogorovMean hφc hφm hK hpq).trans hq)
      (measurableSet_le (measurable_kolmogorovMean hφc hφm hK) measurable_const) hε₀.le hε₁.le
      (fun Ω _ μ _ U hU => measure_kolmogorovMean_le_le_of_hasLaw hφc hφm hφi hK ⟨hε₀, hε₁⟩ hU)
      hPm hP
  · exact prob_le_one.trans (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal hε₁))

end Theorem2

section PowerMean

/-- **Power mean of p-values** (Vovk and Wang, Eq. (8)). Let $K \in \mathbb{N}$ and
$r \in [-\infty, \infty]$. For $p = (p_1, \dots, p_K) \in [0, 1]^K$, the power mean of order $r$
is the real number $M_{r,K}(p)$ given as follows.

* For real $r \ne 0$, $M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$, computed in
  $[0, \infty]$ with $0^c = \infty$ for $c < 0$, $0^c = 0$ for $c > 0$, $\infty + x = \infty$ and
  $\infty^c = 0$ for $c < 0$; for $K = 0$, $0 / 0 = 0$ and a value $\infty$ is read as $0$.
* For $r = 0$, $M_{0,K}(p) = (p_1 \cdots p_K)^{1/K}$, the geometric mean, with $1/0$ read as $0$.
* $M_{\infty,K}(p) = \max(p_1, \dots, p_K)$ and $M_{-\infty,K}(p) = \min(p_1, \dots, p_K)$, both
  read as $0$ for $K = 0$.

Source: introduced here, for the power mean of
[V. Vovk and R. Wang, *Combining p-values via averaging* (Section 3.2, Eq. (8))][vovk2019combining],
which is defined there with the same conventions for real $r \ne 0$. -/
noncomputable def powerMean (r : EReal) (p : Fin K → I) : ℝ :=
  if r = ⊤ then ⨆ k, (p k : ℝ)
  else if r = ⊥ then ⨅ k, (p k : ℝ)
  else if r = 0 then (∏ k, (p k : ℝ)) ^ (K : ℝ)⁻¹
  else (((∑ k, ENNReal.ofReal (p k) ^ r.toReal) / K) ^ r.toReal⁻¹).toReal

/-- **The constant of the power-mean merging functions** (Vovk and Wang, Section 3.2). For
$r \in [-\infty, \infty]$, $c_r = (r + 1)^{1/r}$ for real $r > -1$ with $r \ne 0$, $c_0 = e$,
$c_\infty = 1$, and $c_r = 0$ for $r \le -1$.

Source: introduced here, for the constant $(r + 1)^{1/r}$ of
[V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, before Proposition 3)][vovk2019combining], which is read there as $e$ at $r = 0$ and
as $1$ at $r = \infty$. -/
noncomputable def powerMeanFactor (r : EReal) : ℝ :=
  if r = ⊤ then 1 else if r ≤ -1 then 0 else if r = 0 then Real.exp 1
  else (r.toReal + 1) ^ r.toReal⁻¹

@[simp] theorem powerMean_top (p : Fin K → I) : powerMean ⊤ p = ⨆ k, (p k : ℝ) := by
  simp [powerMean]

@[simp] theorem powerMean_bot (p : Fin K → I) : powerMean ⊥ p = ⨅ k, (p k : ℝ) := by
  simp [powerMean]

@[simp] theorem powerMean_zero (p : Fin K → I) :
    powerMean 0 p = (∏ k, (p k : ℝ)) ^ (K : ℝ)⁻¹ := by
  simp [powerMean]

theorem powerMean_coe {r : ℝ} (hr : r ≠ 0) (p : Fin K → I) :
    powerMean r p = (((∑ k, ENNReal.ofReal (p k) ^ r) / K) ^ r⁻¹).toReal := by
  simp [powerMean, hr]

-- For real `r > -1`, `r` is not below `-1` in `[-∞, ∞]`.
private theorem not_coe_le_neg_one {r : ℝ} (hr : -1 < r) : ¬(r : EReal) ≤ -1 := by
  rw [not_le]
  have h : ((-1 : ℝ) : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.2 hr
  simpa using h

@[simp] theorem powerMeanFactor_top : powerMeanFactor ⊤ = 1 := by
  simp [powerMeanFactor]

@[simp] theorem powerMeanFactor_zero : powerMeanFactor 0 = Real.exp 1 := by
  have h := not_coe_le_neg_one (r := 0) (by norm_num)
  simp only [EReal.coe_zero] at h
  simp [powerMeanFactor, h]

theorem powerMeanFactor_coe {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0) :
    powerMeanFactor r = (r + 1) ^ r⁻¹ := by
  simp [powerMeanFactor, hr0, not_coe_le_neg_one hr]

variable {ε : ℝ}

-- Adapted from the proof of `isMergingFunction_maxFn` in the test module
-- `MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction`, which now applies this
-- lemma to its `maxFn`.
/-- **The maximum of p-values is a merging function** (Vovk and Wang, Proposition 3, the case
$r = \infty$). Let $K \ge 1$. The function $p \mapsto \max(p_1, \dots, p_K)$ on $[0, 1]^K$ is a
merging function: it is increasing, measurable and nonnegative, and
$\mathbb{P}(\max(U_1, \dots, U_K) \le t) \le t$ for every $t \in [0, 1]$ and all random variables
$U_1, \dots, U_K$, each uniform on $[0, 1]$, with arbitrary dependence.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 3)][vovk2019combining], which states it, as the case $r = \infty$, for
$K \ge 2$; the case $K = 1$ is derived here. -/
theorem isMergingFunction_iSup (hK : K ≠ 0) :
    IsMergingFunction fun p : Fin K → I => ⨆ k, (p k : ℝ) := by
  have : Nonempty (Fin K) := ⟨⟨0, Nat.pos_of_ne_zero hK⟩⟩
  set k₀ : Fin K := ⟨0, Nat.pos_of_ne_zero hK⟩
  refine ⟨fun p q hpq => ciSup_mono (Finite.bddAbove_range _) fun k => hpq k,
    Measurable.iSup fun k => measurable_subtype_coe.comp (measurable_pi_apply k),
    fun p => (p k₀).2.1.trans (le_ciSup (Finite.bddAbove_range fun k => (p k : ℝ)) k₀),
    fun Ω _ μ _ U hU t ht => ?_⟩
  calc μ {ω | ⨆ k, (U k ω : ℝ) ≤ t} ≤ μ {ω | (U k₀ ω : ℝ) ≤ t} :=
        measure_mono fun ω hω =>
          (le_ciSup (Finite.bddAbove_range fun k => (U k ω : ℝ)) k₀).trans hω
    _ ≤ ENNReal.ofReal t := isValidPValue_of_hasLaw_uniform (hU k₀) t ht

-- `c · M_{φ,K}` is a merging function when, for every `ε ∈ (0, 1)`, the threshold of Theorem 2
-- is `ε / c`.
private theorem isMergingFunction_const_mul_kolmogorovMean {φ : ℝ → EReal}
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1) ∨ StrictAntiOn φ (Icc 0 1))
    (hφi : IntegrableOn (fun u => (φ u).toReal) (Icc 0 1)) (hK : K ≠ 0) {c : ℝ} (hc : 0 < c)
    (hψ : ∀ ε ∈ Ioo (0 : ℝ) 1, Function.invFunOn φ (Icc 0 1)
      ((ε⁻¹ * ∫ u in (0)..ε, (φ u).toReal : ℝ) : EReal) = ε / c) :
    IsMergingFunction fun p : Fin K → I => c * kolmogorovMean φ p := by
  refine ⟨fun p q hpq => mul_le_mul_of_nonneg_left (monotone_kolmogorovMean hφc hφm hK hpq) hc.le,
    (measurable_kolmogorovMean hφc hφm hK).const_mul c,
    fun p => mul_nonneg hc.le (kolmogorovMean_mem_Icc hφc hφm hK p).1,
    fun Ω _ μ _ U hU => ?_⟩
  rw [isValidPValue_iff_forall_mem_Ioo]
  intro ε hε
  have h := measure_kolmogorovMean_le_le hφc hφm hφi hK hε.1 (P := U)
    (fun k => unitInterval.measurableEmbedding_coe.aemeasurable_comp_iff.1 (hU k).aemeasurable)
    fun k => isValidPValue_of_hasLaw_uniform (hU k)
  rw [hψ ε hε] at h
  have hset : {ω | c * kolmogorovMean φ (fun k => U k ω) ≤ ε} =
      {ω | kolmogorovMean φ (fun k => U k ω) ≤ ε / c} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [le_div_iff₀ hc, mul_comm]
  rw [hset]
  exact h

-- The coercion from `[0, ∞]` to `[-∞, ∞]` commutes with means of `K ≥ 1` terms.
private theorem coe_ennreal_sum_div (hK : K ≠ 0) (a : Fin K → ℝ≥0∞) :
    ((((∑ k, a k) / K : ℝ≥0∞)) : EReal) = (∑ k, (a k : EReal)) / K := by
  have hsum : (((∑ k, a k : ℝ≥0∞)) : EReal) = ∑ k, (a k : EReal) :=
    map_sum (⟨⟨(↑), EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) a _
  have hK' : (((K : ℝ≥0∞)⁻¹ : ℝ≥0∞) : EReal) = (K : EReal)⁻¹ := by
    rw [show (K : ℝ≥0∞) = ((K : ℝ≥0) : ℝ≥0∞) by simp,
      ← ENNReal.coe_inv (by exact_mod_cast hK), EReal.coe_nnreal_eq_coe_real, NNReal.coe_inv,
      EReal.coe_inv]
    simp
  rw [div_eq_mul_inv, EReal.coe_ennreal_mul, hsum, hK', div_eq_mul_inv]

-- The function `u ↦ u^r` of the power mean, with values in `[-∞, ∞]`.
private theorem continuous_rpow_ofReal (r : ℝ) :
    Continuous fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal) :=
  continuous_coe_ennreal_ereal.comp (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)

private theorem strictMonoOn_rpow_ofReal {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) (Icc 0 1) := by
  intro u hu v hv huv
  simp only [EReal.coe_ennreal_lt_coe_ennreal_iff]
  exact ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1).2 huv) hr

private theorem strictAntiOn_rpow_ofReal {r : ℝ} (hr : r < 0) :
    StrictAntiOn (fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) (Icc 0 1) := by
  intro u hu v hv huv
  simp only [EReal.coe_ennreal_lt_coe_ennreal_iff]
  have h := ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1).2 huv)
    (neg_pos.2 hr)
  have key (x : ℝ≥0∞) : x ^ r = (x ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  rw [key (ENNReal.ofReal v), key (ENNReal.ofReal u)]
  exact ENNReal.inv_lt_inv.2 h

private theorem strictMonoOn_or_strictAntiOn_rpow_ofReal {r : ℝ} (hr : r ≠ 0) :
    StrictMonoOn (fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) (Icc 0 1) ∨
      StrictAntiOn (fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) (Icc 0 1) := by
  rcases hr.lt_or_gt with h | h
  · exact Or.inr (strictAntiOn_rpow_ofReal h)
  · exact Or.inl (strictMonoOn_rpow_ofReal h)

private theorem toReal_rpow_ofReal {r u : ℝ} (hu : 0 ≤ u) :
    (((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)).toReal = u ^ r := by
  rw [EReal.toReal_coe_ennreal, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hu]

private theorem integrableOn_rpow_ofReal {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun u => (((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)).toReal) (Icc 0 1) := by
  have h : IntegrableOn (fun u : ℝ => u ^ r) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' hr).1
  exact h.congr_fun (fun u hu => (toReal_rpow_ofReal hu.1).symm) measurableSet_Icc

/-- **Power means as Kolmogorov means** (Vovk and Wang, Eqs. (7) and (8)). Let $K \ge 1$ and let
$r \ne 0$ be real. For $p \in [0, 1]^K$, the power mean
$M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$, computed in $[0, \infty]$ with
$0^c = \infty$ and $\infty^c = 0$ for $c < 0$, $0^c = 0$ for $c > 0$, and $\infty + x = \infty$, is
the Kolmogorov mean $M_{\varphi,K}(p)$ of $\varphi(u) = u^r$, with $0^r = \infty$ for $r < 0$.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Eq. (8))][vovk2019combining], which presents $M_{r,K}$ as one of the means of
Eq. (7). -/
theorem powerMean_coe_eq_kolmogorovMean {r : ℝ} (hr : r ≠ 0) (hK : K ≠ 0) (p : Fin K → I) :
    powerMean r p = kolmogorovMean (fun u => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) p := by
  have hφm := strictMonoOn_or_strictAntiOn_rpow_ofReal hr
  have hφc := (continuous_rpow_ofReal r).continuousOn (s := Icc 0 1)
  set A : ℝ≥0∞ := (∑ k, ENNReal.ofReal (p k) ^ r) / K with hA
  have hKe : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  have hpm : powerMean r p = (A ^ r⁻¹).toReal := powerMean_coe hr p
  have hA1 : A ^ r⁻¹ ≤ 1 := by
    rcases hr.lt_or_gt with h | h
    · refine ENNReal.rpow_le_one_of_one_le_of_neg ?_ (inv_lt_zero.2 h)
      rw [hA, ENNReal.le_div_iff_mul_le (Or.inl hKe) (Or.inl (ENNReal.natCast_ne_top K)), one_mul]
      calc (K : ℝ≥0∞) = ∑ _k : Fin K, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ k, ENNReal.ofReal (p k) ^ r := Finset.sum_le_sum fun k _ =>
          ENNReal.one_le_rpow_of_le_one_of_neg (ENNReal.ofReal_le_one.2 (p k).2.2) h
    · refine ENNReal.rpow_le_one ?_ (inv_nonneg.2 h.le)
      rw [hA, ENNReal.div_le_iff_le_mul (Or.inl hKe) (Or.inl (ENNReal.natCast_ne_top K)), one_mul]
      calc ∑ k, ENNReal.ofReal (p k) ^ r ≤ ∑ _k : Fin K, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ =>
            ENNReal.rpow_le_one (ENNReal.ofReal_le_one.2 (p k).2.2) h.le
        _ = K := by simp
  have hAt : A ^ r⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA1
  have hmem : powerMean r p ∈ Icc (0 : ℝ) 1 := by
    rw [hpm]
    exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])⟩
  have happ : ((ENNReal.ofReal (powerMean r p) ^ r : ℝ≥0∞) : EReal) =
      (∑ k, ((ENNReal.ofReal (p k) ^ r : ℝ≥0∞) : EReal)) / K := by
    rw [hpm, ENNReal.ofReal_toReal hAt, ENNReal.rpow_inv_rpow hr, hA]
    exact coe_ennreal_sum_div hK _
  exact (hφm.elim StrictMonoOn.injOn StrictAntiOn.injOn) hmem (kolmogorovMean_mem_Icc hφc hφm hK p)
    (happ.trans (apply_kolmogorovMean hφc hφm hK p).symm)

/-- **The geometric mean as a Kolmogorov mean** (Vovk and Wang, Section 3). Let $K \ge 1$. For
$p \in [0, 1]^K$, the geometric mean $(p_1 \cdots p_K)^{1/K}$ is the Kolmogorov mean
$M_{\varphi,K}(p)$ of $\varphi(u) = \ln u$, with $\ln 0 = -\infty$.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3, after Eq. (7), and Section 3.2, after Eq. (8))][vovk2019combining]. -/
theorem powerMean_zero_eq_kolmogorovMean (hK : K ≠ 0) (p : Fin K → I) :
    powerMean 0 p = kolmogorovMean (fun u => ENNReal.log (ENNReal.ofReal u)) p := by
  have hφm : StrictMonoOn (fun u => ENNReal.log (ENNReal.ofReal u)) (Icc 0 1) :=
    fun u hu v hv huv =>
      ENNReal.log_strictMono ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1).2 huv)
  have hφc : ContinuousOn (fun u => ENNReal.log (ENNReal.ofReal u)) (Icc 0 1) :=
    (ENNReal.continuous_log.comp ENNReal.continuous_ofReal).continuousOn
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hpm : powerMean 0 p = (∏ k, (p k : ℝ)) ^ (K : ℝ)⁻¹ := powerMean_zero p
  have hprod0 : 0 ≤ ∏ k, (p k : ℝ) := Finset.prod_nonneg fun k _ => (p k).2.1
  have hmem : powerMean 0 p ∈ Icc (0 : ℝ) 1 := by
    rw [hpm]
    exact ⟨Real.rpow_nonneg hprod0 _, Real.rpow_le_one hprod0
      (Finset.prod_le_one₀ (fun k _ => (p k).2.1) fun k _ => (p k).2.2) (inv_nonneg.2 hKpos.le)⟩
  have happ : ENNReal.log (ENNReal.ofReal (powerMean 0 p)) =
      (∑ k, ENNReal.log (ENNReal.ofReal (p k))) / K := by
    rw [hpm]
    by_cases h0 : ∃ k, (p k : ℝ) = 0
    · obtain ⟨k₀, hk₀⟩ := h0
      have hprod : ∏ k, (p k : ℝ) = 0 := Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀
      have hsum : ∑ k, ENNReal.log (ENNReal.ofReal (p k)) = ⊥ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀, ENNReal.ofReal_zero,
          ENNReal.log_zero, EReal.bot_add]
      rw [hprod, Real.zero_rpow (inv_ne_zero hKpos.ne'), hsum,
        EReal.bot_div_of_pos_ne_top (by exact_mod_cast hKpos) (EReal.natCast_ne_top K),
        ENNReal.ofReal_zero, ENNReal.log_zero]
    · simp only [not_exists] at h0
      have hpos (k : Fin K) : 0 < (p k : ℝ) := lt_of_le_of_ne (p k).2.1 (Ne.symm (h0 k))
      have hprod_pos : 0 < ∏ k, (p k : ℝ) := Finset.prod_pos fun k _ => hpos k
      have hsum : ∑ k, ENNReal.log (ENNReal.ofReal (p k)) =
          ((∑ k, Real.log (p k) : ℝ) : EReal) := by
        rw [← Real.coe_toERealAddHom, map_sum]
        exact Finset.sum_congr rfl fun k _ => ENNReal.log_ofReal_of_pos (hpos k)
      rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hprod_pos _), Real.log_rpow hprod_pos,
        Real.log_prod fun k _ => (hpos k).ne', hsum, ← EReal.coe_natCast, ← EReal.coe_div,
        inv_mul_eq_div]
  exact hφm.injOn hmem (kolmogorovMean_mem_Icc hφc (Or.inl hφm) hK p)
    (happ.trans (apply_kolmogorovMean hφc (Or.inl hφm) hK p).symm)

-- For `r > -1`, `r ≠ 0`, the threshold of Theorem 2 for `u ↦ u^r` is `ε (r + 1)^{-1/r}`:
-- the average of `u^r` over `[0, ε]` is `ε^r / (r + 1)`.
private theorem invFunOn_rpow_ofReal_average {r : ℝ} (hr : -1 < r) (hr0 : r ≠ 0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Function.invFunOn (fun u : ℝ => ((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)) (Icc 0 1)
      ((ε⁻¹ * ∫ u in (0)..ε, (((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)).toReal : ℝ) : EReal) =
      ε / (r + 1) ^ r⁻¹ := by
  have hr1 : 0 < r + 1 := by linarith
  have hc1 : 1 ≤ (r + 1) ^ r⁻¹ := by
    rcases hr0.lt_or_gt with h | h
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr1 (by linarith) (inv_nonpos.2 h.le)
    · exact Real.one_le_rpow (by linarith) (inv_nonneg.2 h.le)
  have hc0 : 0 < (r + 1) ^ r⁻¹ := Real.rpow_pos_of_pos hr1 _
  set x := ε / (r + 1) ^ r⁻¹ with hx
  have hx0 : 0 < x := div_pos hε.1 hc0
  have hxI : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx0.le, (div_le_self hε.1.le hc1).trans hε.2.le⟩
  have hint : ∫ u in (0)..ε, (((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)).toReal =
      ε ^ (r + 1) / (r + 1) := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => u ^ r) fun u hu => by
        rw [uIcc_of_le hε.1.le] at hu
        exact toReal_rpow_ofReal hu.1,
      integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne', sub_zero]
  have hval : ((ENNReal.ofReal x ^ r : ℝ≥0∞) : EReal) =
      ((ε⁻¹ * ∫ u in (0)..ε, (((ENNReal.ofReal u ^ r : ℝ≥0∞) : EReal)).toReal : ℝ) : EReal) := by
    rw [hint, ENNReal.ofReal_rpow_of_pos hx0, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.rpow_nonneg hx0.le _), hx, Real.div_rpow hε.1.le hc0.le,
      Real.rpow_inv_rpow hr1.le hr0, Real.rpow_add hε.1, Real.rpow_one]
    congr 1
    field_simp [hε.1.ne']
  rw [← hval]
  exact ((strictMonoOn_or_strictAntiOn_rpow_ofReal hr0).elim StrictMonoOn.injOn
    StrictAntiOn.injOn).leftInvOn_invFunOn hxI

-- The threshold of Theorem 2 for `u ↦ ln u` is `ε / e`: the average of `ln u` over `[0, ε]` is
-- `ln ε - 1`.
private theorem invFunOn_log_ofReal_average (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Function.invFunOn (fun u : ℝ => ENNReal.log (ENNReal.ofReal u)) (Icc 0 1)
      ((ε⁻¹ * ∫ u in (0)..ε, (ENNReal.log (ENNReal.ofReal u)).toReal : ℝ) : EReal) =
      ε / Real.exp 1 := by
  set x := ε / Real.exp 1 with hx
  have hx0 : 0 < x := div_pos hε.1 (Real.exp_pos 1)
  have hxI : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx0.le, (div_le_self hε.1.le (Real.one_le_exp zero_le_one)).trans hε.2.le⟩
  have hint : ∫ u in (0)..ε, (ENNReal.log (ENNReal.ofReal u)).toReal = ε * Real.log ε - ε := by
    rw [intervalIntegral.integral_congr (g := Real.log) fun u hu => ?_, integral_log]
    · simp
    · rw [uIcc_of_le hε.1.le] at hu
      rcases hu.1.lt_or_eq with hu0 | rfl
      · rw [ENNReal.log_ofReal_of_pos hu0, EReal.toReal_coe]
      · simp
  have hval : ENNReal.log (ENNReal.ofReal x) =
      ((ε⁻¹ * ∫ u in (0)..ε, (ENNReal.log (ENNReal.ofReal u)).toReal : ℝ) : EReal) := by
    rw [hint, ENNReal.log_ofReal_of_pos hx0, hx, Real.log_div hε.1.ne' (Real.exp_pos 1).ne',
      Real.log_exp]
    congr 1
    field_simp [hε.1.ne']
  rw [← hval]
  have hφm : StrictMonoOn (fun u => ENNReal.log (ENNReal.ofReal u)) (Icc 0 1) :=
    fun u hu v hv huv =>
      ENNReal.log_strictMono ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1).2 huv)
  exact hφm.injOn.leftInvOn_invFunOn hxI

/-- **Power-mean merging functions** (Vovk and Wang, Proposition 3, first part). Let
$r \in (-1, \infty]$ and $K \ge 1$, and let $c_r = (r + 1)^{1/r}$, read as $e$ at $r = 0$ and as
$1$ at $r = \infty$. Let $M_{r,K}$ be the power mean of order $r$ on $[0, 1]^K$:
$M_{r,K}(p) = \bigl((p_1^r + \dots + p_K^r) / K\bigr)^{1/r}$ for real $r \ne 0$, computed in
$[0, \infty]$ with $0^c = \infty$ and $\infty^c = 0$ for $c < 0$, $0^c = 0$ for $c > 0$, and
$\infty + x = \infty$; the geometric mean $(p_1 \cdots p_K)^{1/K}$ for $r = 0$; and the maximum
for $r = \infty$. Then $c_r M_{r,K}$ is a merging function: it is increasing, measurable
and nonnegative, and $\mathbb{P}(c_r M_{r,K}(U_1, \dots, U_K) \le t) \le t$ for every
$t \in [0, 1]$ and all random variables $U_1, \dots, U_K$, each uniform on $[0, 1]$, with
arbitrary dependence.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 3)][vovk2019combining], which states it for $K \ge 2$; the case
$K = 1$ is derived here. -/
theorem isMergingFunction_powerMeanFactor_mul_powerMean {r : EReal} (hr : -1 < r) (hK : K ≠ 0) :
    IsMergingFunction fun p : Fin K → I => powerMeanFactor r * powerMean r p := by
  by_cases htop : r = ⊤
  · subst htop
    simpa using isMergingFunction_iSup hK
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : EReal) = r :=
    ⟨r.toReal, EReal.coe_toReal htop (ne_bot_of_gt hr)⟩
  have hs : -1 < s := by
    have h : ((-1 : ℝ) : EReal) < (s : EReal) := by simpa using hr
    exact EReal.coe_lt_coe_iff.1 h
  rcases eq_or_ne s 0 with rfl | hs0
  · have hF : (fun p : Fin K → I =>
        powerMeanFactor ((0 : ℝ) : EReal) * powerMean ((0 : ℝ) : EReal) p) =
        fun p => Real.exp 1 * kolmogorovMean (fun u => ENNReal.log (ENNReal.ofReal u)) p := by
      funext p
      rw [EReal.coe_zero, powerMean_zero_eq_kolmogorovMean hK p, powerMeanFactor_zero]
    have hφm : StrictMonoOn (fun u => ENNReal.log (ENNReal.ofReal u)) (Icc 0 1) :=
      fun u hu v hv huv =>
        ENNReal.log_strictMono ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1).2 huv)
    have hφi : IntegrableOn (fun u => (ENNReal.log (ENNReal.ofReal u)).toReal) (Icc 0 1) := by
      have h : IntegrableOn Real.log (Icc 0 1) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
      refine h.congr_fun (fun u hu => ?_) measurableSet_Icc
      rcases hu.1.lt_or_eq with hu0 | rfl
      · rw [ENNReal.log_ofReal_of_pos hu0, EReal.toReal_coe]
      · simp
    rw [hF]
    exact isMergingFunction_const_mul_kolmogorovMean
      (ENNReal.continuous_log.comp ENNReal.continuous_ofReal).continuousOn (Or.inl hφm) hφi hK
      (Real.exp_pos 1) fun ε hε => invFunOn_log_ofReal_average hε
  · have hF : (fun p : Fin K → I => powerMeanFactor (s : EReal) * powerMean (s : EReal) p) =
        fun p => (s + 1) ^ s⁻¹ *
          kolmogorovMean (fun u => ((ENNReal.ofReal u ^ s : ℝ≥0∞) : EReal)) p := by
      funext p
      rw [powerMean_coe_eq_kolmogorovMean hs0 hK p, powerMeanFactor_coe hs hs0]
    rw [hF]
    exact isMergingFunction_const_mul_kolmogorovMean (continuous_rpow_ofReal s).continuousOn
      (strictMonoOn_or_strictAntiOn_rpow_ofReal hs0) (integrableOn_rpow_ofReal hs) hK
      (Real.rpow_pos_of_pos (by linarith) _) fun ε hε => invFunOn_rpow_ofReal_average hs hs0 hε

/-- **The maximum family is asymptotically precise** (Vovk and Wang, Proposition 3, the case
$r = \infty$). Let $M_{\infty,K}(p) = \max(p_1, \dots, p_K)$ on $[0, 1]^K$ and $c_\infty = 1$.
Then $(c_\infty M_{\infty,K})_{K \ge 2}$ is an asymptotically precise family: for every
$K \ge 2$, $c_\infty M_{\infty,K}$ is a merging function, while for every $a \in (0, 1)$,
$a\, c_\infty M_{\infty,K}$ fails to be a merging function once $K$ is large enough.

Source: [V. Vovk and R. Wang, *Combining p-values via averaging*
(Section 3.2, Proposition 3)][vovk2019combining], which states it for every $r \in (-1, \infty]$. -/
theorem isAsymptoticallyPreciseFamily_powerMean_top :
    IsAsymptoticallyPreciseFamily fun K (p : Fin K → I) => powerMeanFactor ⊤ * powerMean ⊤ p := by
  refine ⟨fun K hK => isMergingFunction_powerMeanFactor_mul_powerMean
      (by simpa using EReal.coe_lt_top (-1)) (by omega),
    fun a ha => Filter.eventually_atTop.2 ⟨1, fun K hK hF => ?_⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  -- With every `U k` the identity of `[0, 1]`, `a · max_k U_k ≤ a` holds everywhere. The same
  -- variables appear in the maximum-family example of the test module
  -- `MathlibExtTest.Probability.Statistics.MultipleTesting.MergingFunction`, there with the event
  -- `a · max_k U_k ≤ a / 2`.
  have hU : HasLaw (fun ω : I => (ω : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) volume :=
    ⟨measurable_subtype_coe.aemeasurable, unitInterval.measurePreserving_coe.map_eq⟩
  have h := hF.2.2.2 I volume (fun _ ω => ω) (fun _ => hU) a ⟨ha.1.le, ha.2.le⟩
  have huniv : {ω : I | a * (powerMeanFactor ⊤ * powerMean ⊤ fun _ : Fin K => ω) ≤ a} = univ := by
    refine eq_univ_of_forall fun ω => ?_
    simp only [mem_ofPred_eq, powerMeanFactor_top, powerMean_top, ciSup_const, one_mul]
    exact mul_le_of_le_one_right ha.1.le ω.2.2
  rw [huniv, measure_univ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff ha.1.le] at h
  exact absurd h (not_le.2 ha.2)

end PowerMean

end MathlibExt.Probability.Statistics.MultipleTesting
