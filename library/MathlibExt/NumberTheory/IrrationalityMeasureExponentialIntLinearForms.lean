/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.NumberTheory.DiophantineApproximation.IrrationalityExponent

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrationality measure from exponential integer linear forms

Eventually nonzero integer linear forms with denominator logarithmic upper limit at most
`σ > 0` and logarithmic error rate `-τ < 0` imply irrationality and the bound
`μ(α) ≤ 1 + σ / τ`. The proof converts the limits to exponential bounds and uses
integer determinants to exclude better rational approximations.

## Main results

* [`MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted.irrationalityMeasure_exponential_int_linear_forms`](https://github.com/facebookresearch/atlas-lean)
  proves irrationality and the upper bound on the irrationality exponent.

The private helpers
`MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted.exponential_bounds`,
`MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted.determinant_bound`, and
`MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted.eventual_exclusion`
provide exponential estimates, the determinant inequality, and eventual exclusion of
rational approximations, respectively.

## References

* M. Hata, *Rational approximations to $\pi$ and some other numbers*, Acta Arithmetica
63 (1993), no. 4, pp. 335–349, Remark 2.1, a related form for irrational $\alpha$ with
$\lim_{n \to \infty} \frac{\log |q_n|}{n} = \sigma$ and
$\limsup_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} \le -\tau$,
https://doi.org/10.4064/aa-63-4-335-349.
* G. Rhin and C. Viola, *On a permutation group related to $\zeta(2)$*, Acta
Arithmetica 77 (1996), no. 1, pp. 23–56, Lemma 2.1,
https://doi.org/10.4064/aa-77-1-23-56.
* J. M. Borwein and P. B. Borwein, *Pi and the AGM: A Study in Analytic Number Theory
and Computational Complexity*, Wiley-Interscience, 1987, §11.3, Lemma 11.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted

open Filter
open scoped Topology

private lemma exponential_bounds (α : ℝ) (p q : ℕ → ℤ) (σ τ S T U : ℝ)
    (hS : σ < S) (hT : T < τ) (hU : τ < U)
    (hne : ∀ᶠ n in atTop, (q n : ℝ) * α - (p n : ℝ) ≠ 0)
    (hD : limsup (fun n : ℕ => if q n = 0 then (⊥ : EReal)
      else (((Real.log |(q n : ℝ)| / (n : ℝ) : ℝ) : EReal))) atTop ≤ (σ : EReal))
    (hE : Tendsto (fun n : ℕ => Real.log |(q n : ℝ) * α - (p n : ℝ)| / (n : ℝ))
      atTop (𝓝 (-τ))) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-U * n) ≤ |(q n : ℝ) * α - (p n : ℝ)| ∧
      |(q n : ℝ) * α - (p n : ℝ)| ≤ Real.exp (-T * n) ∧
      |(q n : ℝ)| ≤ Real.exp (S * n) := by
  have hD' := eventually_lt_of_limsup_lt (hD.trans_lt (EReal.coe_lt_coe_iff.mpr hS))
  have hE₁ := hE.eventually_const_lt (show -U < -τ by linarith)
  have hE₂ := hE.eventually_lt_const (show -τ < -T by linarith)
  filter_upwards [hne, hD', hE₁, hE₂, eventually_gt_atTop 0] with n hn hd he₁ he₂ hn₀
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hepos : 0 < |(q n : ℝ) * α - (p n : ℝ)| := abs_pos.mpr hn
  have hlower : -U * n < Real.log |(q n : ℝ) * α - (p n : ℝ)| :=
    (lt_div_iff₀ hnpos).mp he₁
  have hupper : Real.log |(q n : ℝ) * α - (p n : ℝ)| < -T * n :=
    (div_lt_iff₀ hnpos).mp he₂
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.exp_lt_exp.mpr hlower).le.trans_eq (Real.exp_log hepos)
  · rw [← Real.exp_log hepos]
    exact (Real.exp_lt_exp.mpr hupper).le
  · by_cases hq : q n = 0
    · simp [hq, (Real.exp_pos _).le]
    · simp only [hq, ↓reduceIte, EReal.coe_lt_coe_iff] at hd
      have hqpos : 0 < |(q n : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
      rw [← Real.exp_log hqpos]
      exact (Real.exp_lt_exp.mpr ((div_lt_iff₀ hnpos).mp hd)).le

private lemma determinant_bound (α L : ℝ) (p q a : ℤ) (b : ℕ)
    (hb : 0 < b) (hL : L ≤ |(q : ℝ) * α - p|)
    (hsmall : |(q : ℝ) * α - p| ≤ 1 / (2 * (b : ℝ))) :
    L ≤ |(q : ℝ)| * |α - (a : ℝ) / b| := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hid : (q : ℝ) * a - (b : ℝ) * p =
      (b : ℝ) * ((q : ℝ) * α - p) -
        (b : ℝ) * (q : ℝ) * (α - (a : ℝ) / b) := by
    field_simp
    ring
  by_cases hd : q * a - (b : ℤ) * p = 0
  · have hd' : (q : ℝ) * a - (b : ℝ) * p = 0 := by exact_mod_cast hd
    have heq : (q : ℝ) * α - p = (q : ℝ) * (α - (a : ℝ) / b) := by
      nlinarith [hid]
    simpa only [heq, abs_mul] using hL
  · have hone : (1 : ℝ) ≤ |(q : ℝ) * a - (b : ℝ) * p| := by
      exact_mod_cast Int.one_le_abs hd
    have htriangle : |(b : ℝ) * ((q : ℝ) * α - p) -
        (b : ℝ) * (q : ℝ) * (α - (a : ℝ) / b)| ≤
        |(b : ℝ) * ((q : ℝ) * α - p)| +
        |(b : ℝ) * (q : ℝ) * (α - (a : ℝ) / b)| :=
      by
        simpa using abs_sub_le ((b : ℝ) * ((q : ℝ) * α - p)) 0
          ((b : ℝ) * (q : ℝ) * (α - (a : ℝ) / b))
    rw [← hid, abs_mul, abs_mul, abs_mul, abs_of_pos hbpos] at htriangle
    have hhalf : (b : ℝ) * |(q : ℝ) * α - p| ≤ 1 / 2 := by
      have hh := (le_div_iff₀ (show 0 < 2 * (b : ℝ) by positivity)).mp hsmall
      nlinarith
    nlinarith


private lemma eventual_exclusion (α S T U t : ℝ) (p q : ℕ → ℤ)
    (hS : 0 ≤ S) (hT : 0 < T) (hU : 0 < U) (hgap : S + U < t * T)
    (hbounds : ∀ᶠ n : ℕ in atTop,
      Real.exp (-U * n) ≤ |(q n : ℝ) * α - (p n : ℝ)| ∧
      |(q n : ℝ) * α - (p n : ℝ)| ≤ Real.exp (-T * n) ∧
      |(q n : ℝ)| ≤ Real.exp (S * n)) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℤ, (b : ℝ) ^ (-t) ≤ |α - (a : ℝ) / b| := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbounds
  let K := (S + U) / T
  have hKt : K < t := (div_lt_iff₀ hT).mpr hgap
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlog.eventually_gt_atTop
    (max (T * N) ((K * Real.log 2 + S + U) / (t - K)))
  filter_upwards [hlarge, eventually_gt_atTop 0] with b hb hb₀ a
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb₀
  have hlog₀ : 0 < Real.log (b : ℝ) :=
    lt_of_le_of_lt (by positivity : 0 ≤ T * (N : ℝ)) ((le_max_left _ _).trans_lt hb)
  have hlogmul : Real.log (2 * (b : ℝ)) = Real.log 2 + Real.log (b : ℝ) :=
    Real.log_mul (by norm_num) hbpos.ne'
  have hlog₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  let x := Real.log (2 * (b : ℝ)) / T
  let n := Nat.ceil x
  have hx : 0 ≤ x := by dsimp [x]; rw [hlogmul]; positivity
  have hnx : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnupper : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have hNn : N ≤ n := by
    have hNx : (N : ℝ) < x := by
      apply (lt_div_iff₀ hT).mpr
      rw [hlogmul]
      nlinarith [(le_max_left _ _).trans_lt hb]
    exact_mod_cast hNx.le.trans hnx
  obtain ⟨hlower, hupper, hden⟩ := hN n hNn
  have hsmall : |(q n : ℝ) * α - (p n : ℝ)| ≤ 1 / (2 * (b : ℝ)) := by
    apply hupper.trans
    rw [← Real.exp_log (show 0 < 2 * (b : ℝ) by positivity), one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh := (div_le_iff₀ hT).mp hnx
    linarith
  have hscale : (S + U) * (n : ℝ) < t * Real.log (b : ℝ) := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hKt)).mp ((le_max_right _ _).trans_lt hb)
    have hnn := mul_le_mul_of_nonneg_left hnupper (show 0 ≤ S + U by linarith)
    have heq : (S + U) * (x + 1) = K * Real.log (b : ℝ) + K * Real.log 2 + S + U := by
      dsimp [x, K]
      rw [hlogmul]
      ring
    rw [heq] at hnn
    nlinarith
  apply le_of_not_gt
  intro happ
  rw [Real.rpow_def_of_pos hbpos] at happ
  have hdet := determinant_bound α (Real.exp (-U * n)) (p n) (q n) a b hb₀ hlower hsmall
  have hcontra : |(q n : ℝ)| * |α - (a : ℝ) / b| < Real.exp (-U * n) := calc
    _ ≤ Real.exp (S * n) * |α - (a : ℝ) / b| :=
      mul_le_mul_of_nonneg_right hden (abs_nonneg _)
    _ < Real.exp (S * n) * Real.exp (Real.log (b : ℝ) * -t) :=
      mul_lt_mul_of_pos_left happ (Real.exp_pos _)
    _ = Real.exp (S * n + Real.log (b : ℝ) * -t) := (Real.exp_add _ _).symm
    _ < Real.exp (-U * n) := Real.exp_lt_exp.mpr (by nlinarith [hscale])
  exact hcontra.not_ge hdet



/-- **Irrationality measure from exponential integer linear forms.** Let $\alpha \in \mathbb{R}$,
and suppose $(p_n)_{n \in \mathbb{N}}$ and $(q_n)_{n \in \mathbb{N}}$ are sequences of integers
with $q_n \alpha - p_n \ne 0$ for all sufficiently large $n$. If there exist positive real numbers
$\sigma > 0$ and $\tau > 0$ such that
$$\limsup_{n \to \infty} \frac{\log |q_n|}{n} \le \sigma
\qquad\text{and}\qquad
\lim_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} = -\tau,$$
where $\log$ is the natural logarithm and $\log 0 = -\infty$ is understood in the upper limit,
then $\alpha$ is irrational and its irrationality exponent $\mu(\alpha)$ satisfies
$$\mu(\alpha) \le 1 + \frac{\sigma}{\tau}.$$

The sequences are indexed by $\mathbb{N}$; the finitely many additional indices do not affect
the limits. The upper limit is taken in the extended reals, with value $-\infty$ at indices
where $q_n = 0$.

Source: M. Hata, *Rational approximations to $\pi$ and some other numbers*, Acta Arithmetica
63 (1993), no. 4, pp. 335–349, Remark 2.1, a related form for irrational $\alpha$ with
$\lim_{n \to \infty} \frac{\log |q_n|}{n} = \sigma$ and
$\limsup_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} \le -\tau$,
https://doi.org/10.4064/aa-63-4-335-349.
Source: G. Rhin and C. Viola, *On a permutation group related to $\zeta(2)$*, Acta
Arithmetica 77 (1996), no. 1, pp. 23–56, Lemma 2.1,
https://doi.org/10.4064/aa-77-1-23-56.
Source: J. M. Borwein and P. B. Borwein, *Pi and the AGM: A Study in Analytic Number Theory
and Computational Complexity*, Wiley-Interscience, 1987, §11.3, Lemma 11.1. -/
public theorem irrationalityMeasure_exponential_int_linear_forms
    (α : ℝ) (p q : ℕ → ℤ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hne : ∀ᶠ n in Filter.atTop, (q n : ℝ) * α - (p n : ℝ) ≠ 0)
    (hD : Filter.limsup (fun n : ℕ => if q n = 0 then (⊥ : EReal)
      else (((Real.log |(q n : ℝ)| / (n : ℝ) : ℝ) : EReal))) Filter.atTop ≤ (σ : EReal))
    (hE : Filter.Tendsto (fun n : ℕ => Real.log |(q n : ℝ) * α - (p n : ℝ)| / (n : ℝ))
      Filter.atTop (nhds (-τ))) :
    Irrational α ∧ Real.irrationalityExponent α ≤ ENNReal.ofReal (1 + σ / τ)
    := by
  have hirr : Irrational α := by
    rintro ⟨r, rfl⟩
    have hb : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hbnd := exponential_bounds (r : ℝ) p q σ τ (σ + 1) (τ / 2) (τ + 1)
      (by linarith) (by linarith) (by linarith) hne hD hE
    have hexp : Tendsto (fun n : ℕ => Real.exp (-(τ / 2) * (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < τ / 2 by positivity))
    obtain ⟨n, hn, hsmall⟩ := (hbnd.and (hexp.eventually_lt_const (one_div_pos.mpr hb))).exists
    have hid : (q n : ℝ) * r.num - (r.den : ℝ) * p n =
        (r.den : ℝ) * ((q n : ℝ) * (r : ℝ) - p n) := by
      rw [Rat.cast_def]
      field_simp
    have hi : q n * r.num - (r.den : ℤ) * p n ≠ 0 := by
      intro hi
      have hi' : (q n : ℝ) * r.num - (r.den : ℝ) * p n = 0 := by exact_mod_cast hi
      rw [hid, mul_eq_zero] at hi'
      have he := hi'.resolve_left hb.ne'
      have hp := hn.1
      rw [he, abs_zero] at hp
      exact (not_le_of_gt (Real.exp_pos _)) hp
    have hone : (1 : ℝ) ≤ |(q n : ℝ) * r.num - (r.den : ℝ) * p n| := by
      exact_mod_cast Int.one_le_abs hi
    rw [hid, abs_mul, abs_of_pos hb] at hone
    have hlt : |(q n : ℝ) * (r : ℝ) - p n| < 1 / (r.den : ℝ) :=
      hn.2.1.trans_lt hsmall
    have hh := (lt_div_iff₀ hb).mp hlt
    nlinarith
  refine ⟨hirr, ?_⟩
  rw [Real.irrationalityExponent_eq_sSup_liouvilleWith]
  apply sSup_le
  rintro _ ⟨t, hliouville, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra ht
  have ht' : 1 + σ / τ < t := lt_of_not_ge ht
  let s := (1 + σ / τ + t) / 2
  have hs₁ : 1 + σ / τ < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s]; linarith
  have hs : 1 < s := by
    have hh := div_pos hσ hτ
    linarith
  have hδ : 0 < s * τ - σ - τ := by
    have hh := (div_lt_iff₀ hτ).mp (show σ / τ < s - 1 by linarith)
    nlinarith
  let ε := min (τ / 2) ((s * τ - σ - τ) / (2 * (s + 2)))
  have hε : 0 < ε := lt_min (by positivity) (div_pos hδ (by linarith))
  have hετ : ε ≤ τ / 2 := min_le_left _ _
  have hεδ : ε * (2 * (s + 2)) ≤ s * τ - σ - τ :=
    (le_div_iff₀ (show 0 < 2 * (s + 2) by linarith)).mp (min_le_right _ _)
  have hgap : (σ + ε) + (τ + ε) < s * (τ - ε) := by nlinarith
  have hbnd := exponential_bounds α p q σ τ (σ + ε) (τ - ε) (τ + ε)
    (by linarith) (by linarith) (by linarith) hne hD hE
  have hexclude := eventual_exclusion α (σ + ε) (τ - ε) (τ + ε) s p q
    (by linarith) (by linarith) (by linarith) hgap hbnd
  obtain ⟨b, hb, a, _, ha⟩ := (hexclude.and_frequently
    (hliouville.frequently_lt_rpow_neg hst)).exists
  exact ha.not_ge (hb a)


end MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted
