/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Ecology.LevinsMetapopulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The Levins model with time-varying colonization and extinction

The Levins patch-occupancy model of `Domains.Biology.Ecology.LevinsMetapopulation`, whose right-hand
side `balance` it reuses, with rates that change in time: the fraction $p(t)$ of occupied patches
follows $p' = c(t) p (1 - p) - e(t) p$ with a colonization rate $c$ and an extinction rate $e$
(Robledo and Bustamante). The difference $\mathcal D = e - c$ of the two forces drives the linear
equation $x' = \mathcal D(t) x$, with transition function
$\Phi(t, s) = \exp\bigl(\int_s^t \mathcal D(r)\,dr\bigr)$, and its lower and upper Bohl exponents
$\beta^\mp(\mathcal D)$, the lower and upper limits of the averages
$\frac{1}{t - s} \int_s^t \mathcal D(r)\,dr$ as $t - s \to \infty$ (`lowerBohl`, `upperBohl`), are
the ends of its exponential dichotomy spectrum (`dichotomySpectrum`). For $p(0) > 0$ the
substitution $u = 1/p$ turns the Levins equation into $u' = \mathcal D(t) u + c(t)$, whose solution
gives $p$ in closed form, and the position of $0$ relative to the spectrum decides between
persistence, exponential extinction and a lower limit $0$.

## Main results

- `dichotomySpectrum_eq_Icc`: for a continuous $D$ bounded on $[0, \infty)$,
  $\beta^-(D) \le \beta^+(D)$ and the dichotomy spectrum is $[\beta^-(D), \beta^+(D)]$.
- `dichotomySpectrum_const`: for a constant $D \equiv d$ the spectrum is $\{d\}$.
- `solution_formula_and_trichotomy`: for continuous rates with $c_* \le c \le B$, $c_* > 0$, and
  $|e| \le B$, every solution with $p(0) > 0$ is
  $p(t) = 1 / \bigl(\Phi(t, 0)/p(0) + \int_0^t \Phi(t, s) c(s)\,ds\bigr)$; if
  $\beta^+(\mathcal D) < 0$ it is asymptotically equivalent to
  $\bigl(\int_0^t \Phi(t, s) c(s)\,ds\bigr)^{-1}$, with an exponentially small error in $1/p$ and
  a difference that tends to $0$; if
  $\beta^-(\mathcal D) > 0$ it decays exponentially; and if
  $0 \in [\beta^-(\mathcal D), \beta^+(\mathcal D)]$ its lower limit is $0$.

## Notes

The rates are functions on $\mathbb R$, as in the statements of the source's Theorems 1 and 2 (its
Section 2.2 takes them on $[0, \infty)$), with the bounds and continuity assumed on all of
$\mathbb R$; the conclusions involve only their values on $[0, \infty)$. The extinction rate needs
no sign: the results hold for every continuous $e$ with $|e| \le B$, positive or not. The positive
lower bound $c_*$ of the colonization rate is used only for the asymptotic equivalence when
$\beta^+(\mathcal D) < 0$ and for the lower limit when
$0 \in [\beta^-(\mathcal D), \beta^+(\mathcal D)]$; the other conclusions use only $0 \le c \le B$.
The source assumes the bound throughout, as (2.5) of its Section 2.2. It refers the proof of the
equality of the spectrum with the interval of Bohl exponents to [1] of its bibliography; it is
proved here directly, for scalar equations.

## References

- G. Robledo and R. Bustamante, "Generalizing the Levins metapopulation model to time varying
  colonization and extinction rates", arXiv:2504.20396v1 (2025), the version read: Section 2.2
  ((2.4) and (2.5)), Section 3.1 ((3.8) and (3.9)), Section 3.2, Appendix A (Definitions 1 and 2,
  Propositions 1 and 2, Theorem 1) and Appendix B (Proposition 3, Theorem 2). Published as
  R. Bustamante and G. Robledo, "Generalizing the Levins metapopulation model onto time varying
  colonization and extinction rates", Journal of Mathematical Biology 93(6) (2026), 67,
  https://doi.org/10.1007/s00285-026-02485-0 (not read).
-/

@[expose] public section

namespace Domains.Biology.Ecology.LevinsTimeVarying

open Filter Topology MeasureTheory intervalIntegral Real Set Asymptotics
open MathlibExt.Biology.Ecology.LevinsMetapopulation (balance)

/-- **Lower Bohl exponent.** For $D : \mathbb R \to \mathbb R$, the lower limit $\beta^-(D)$ of the
averages $\frac{1}{t - s} \int_s^t D(r)\,dr$ over the pairs $0 \le s < t$ as $t - s \to \infty$.
Lean's lower limit on $\mathbb R$ is the true one when that is finite, and $0$ when it is infinite.

Source: introduced here, for the lower average (3.8) of G. Robledo and R. Bustamante,
"Generalizing the Levins metapopulation model to time varying colonization and extinction rates",
arXiv:2504.20396v1 (2025), Section 3.1. -/
noncomputable def lowerBohl (D : ℝ → ℝ) : ℝ :=
  liminf (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1))
    (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})

/-- **Upper Bohl exponent.** For $D : \mathbb R \to \mathbb R$, the upper limit $\beta^+(D)$ of the
averages $\frac{1}{t - s} \int_s^t D(r)\,dr$ over the pairs $0 \le s < t$ as $t - s \to \infty$.
Lean's upper limit on $\mathbb R$ is the true one when that is finite, and $0$ when it is infinite.

Source: introduced here, for the upper average (3.9) of G. Robledo and R. Bustamante,
"Generalizing the Levins metapopulation model to time varying colonization and extinction rates",
arXiv:2504.20396v1 (2025), Section 3.1. -/
noncomputable def upperBohl (D : ℝ → ℝ) : ℝ :=
  limsup (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1))
    (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})

/-- **The exponential dichotomy spectrum of a scalar linear equation.** For a function
$D : \mathbb R \to \mathbb R$ and $\ell \in \mathbb R$, the shifted equation $x' = (D(t) - \ell) x$
has an exponential dichotomy on $[0, \infty)$ when there are $K \ge 1$ and $\alpha > 0$ with
$\exp\bigl(\int_s^t (D(r) - \ell)\,dr\bigr) \le K e^{-\alpha (t - s)}$ for all $0 \le s \le t$, or
$L \ge 1$ and $\eta > 0$ with
$\exp\bigl(\int_s^\tau (D(r) - \ell)\,dr\bigr) \le L e^{-\eta (s - \tau)}$ for all
$0 \le \tau \le s$. The exponential dichotomy spectrum $\Sigma(D)$ is the set of the $\ell$ for
which the shifted equation has no exponential dichotomy on $[0, \infty)$. For a locally integrable
$D$, $\exp\bigl(\int_s^t (D(r) - \ell)\,dr\bigr) = \Phi(t, s) e^{-\ell (t - s)}$, where
$\Phi(t, s) = \exp\bigl(\int_s^t D(r)\,dr\bigr)$ is the transition function of $x' = D(t) x$; when
$D$ is not integrable between $s$ and $t$, the integral of $D - \ell$ there is read as $0$, and the
exponential is $1$.

Source: introduced here, for the spectrum of G. Robledo and R. Bustamante, "Generalizing the Levins
metapopulation model to time varying colonization and extinction rates", arXiv:2504.20396v1 (2025),
Appendix A, Definitions 1 and 2, which are given there for the difference $D = e - c$ of the
extinction and colonization rates. -/
noncomputable def dichotomySpectrum (D : ℝ → ℝ) : Set ℝ :=
  {ℓ | ¬ ((∃ K ≥ 1, ∃ α > 0, ∀ s t, 0 ≤ s → s ≤ t →
            exp (∫ r in s..t, (D r - ℓ)) ≤ K * exp (-(α * (t - s)))) ∨
          (∃ L ≥ 1, ∃ η > 0, ∀ τ s, 0 ≤ τ → τ ≤ s →
            exp (∫ r in s..τ, (D r - ℓ)) ≤ L * exp (-(η * (s - τ)))))}

/-! ### The Bohl filter -/

private theorem eventually_bohl_iff {P : ℝ × ℝ → Prop} :
    (∀ᶠ q in comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1}, P q) ↔
      ∃ N, ∀ s t, 0 ≤ s → N ≤ t - s → P (s, t) := by
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun s t hs h => hN (t - s) h (s, t) rfl hs⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun b hb q hq h0 => ?_⟩
    obtain ⟨s, t⟩ := q
    exact hN s t h0 (by simp only at hq; linarith)

private theorem bohl_neBot :
    (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1}).NeBot := by
  have h : Tendsto (fun t : ℝ => ((0 : ℝ), t)) atTop
      (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (Eventually.of_forall
      fun t => le_refl (0 : ℝ))⟩
    have : ((fun q : ℝ × ℝ => q.2 - q.1) ∘ fun t : ℝ => ((0 : ℝ), t)) = id := by
      funext t; simp
    rw [this]
    exact tendsto_id
  exact h.neBot

private theorem abs_integral_le {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : |∫ r in s..t, D r| ≤ B * (t - s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := D) (C := B)
    (fun r hr => by
      rw [Set.uIoc_of_le hst] at hr
      exact hB r (by linarith [hr.1]))
  rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - s)] at this

private theorem avg_bounded {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) :
    ∀ᶠ q in comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1},
      |(∫ r in q.1..q.2, D r) / (q.2 - q.1)| ≤ B := by
  refine eventually_bohl_iff.2 ⟨1, fun s t hs h => ?_⟩
  have hpos : 0 < t - s := by linarith
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact abs_integral_le hB hs (by linarith)

private theorem upperBohl_lt_imp {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {a : ℝ}
    (h : upperBohl D < a) : ∃ N > 0, ∀ s t, 0 ≤ s → N ≤ t - s → ∫ r in s..t, D r < a * (t - s) := by
  have hb : IsBoundedUnder (· ≤ ·) (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})
      (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1)) :=
    isBoundedUnder_of_eventually_le ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).2)
  obtain ⟨N, hN⟩ := eventually_bohl_iff.1 (eventually_lt_of_limsup_lt h hb)
  refine ⟨max N 1, by positivity, fun s t hs hst => ?_⟩
  have hpos : 0 < t - s := by linarith [le_max_right N 1]
  have := hN s t hs (le_trans (le_max_left N 1) hst)
  simp only at this
  rwa [div_lt_iff₀ hpos] at this

private theorem lt_lowerBohl_imp {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {a : ℝ}
    (h : a < lowerBohl D) : ∃ N > 0, ∀ s t, 0 ≤ s → N ≤ t - s → a * (t - s) < ∫ r in s..t, D r := by
  have hb : IsBoundedUnder (· ≥ ·) (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})
      (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1)) :=
    isBoundedUnder_of_eventually_ge ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).1)
  obtain ⟨N, hN⟩ := eventually_bohl_iff.1 (eventually_lt_of_lt_liminf h hb)
  refine ⟨max N 1, by positivity, fun s t hs hst => ?_⟩
  have hpos : 0 < t - s := by linarith [le_max_right N 1]
  have := hN s t hs (le_trans (le_max_left N 1) hst)
  simp only at this
  rwa [lt_div_iff₀ hpos] at this

private theorem upperBohl_le_of {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {a : ℝ}
    (h : ∃ N, ∀ s t, 0 ≤ s → N ≤ t - s → ∫ r in s..t, D r ≤ a * (t - s)) : upperBohl D ≤ a := by
  have := bohl_neBot
  obtain ⟨N, hN⟩ := h
  have hc : IsCoboundedUnder (· ≤ ·) (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})
      (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1)) :=
    isCoboundedUnder_le_of_eventually_le _ ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).1)
  refine limsup_le_of_le hc (eventually_bohl_iff.2 ⟨max N 1, fun s t hs hst => ?_⟩)
  have hpos : 0 < t - s := by linarith [le_max_right N 1]
  simp only
  rw [div_le_iff₀ hpos]
  exact hN s t hs (le_trans (le_max_left N 1) hst)

private theorem le_lowerBohl_of {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {a : ℝ}
    (h : ∃ N, ∀ s t, 0 ≤ s → N ≤ t - s → a * (t - s) ≤ ∫ r in s..t, D r) : a ≤ lowerBohl D := by
  have := bohl_neBot
  obtain ⟨N, hN⟩ := h
  have hc : IsCoboundedUnder (· ≥ ·) (comap (fun q : ℝ × ℝ => q.2 - q.1) atTop ⊓ 𝓟 {q | 0 ≤ q.1})
      (fun q : ℝ × ℝ => (∫ r in q.1..q.2, D r) / (q.2 - q.1)) :=
    isCoboundedUnder_ge_of_eventually_le _ ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).2)
  refine le_liminf_of_le hc (eventually_bohl_iff.2 ⟨max N 1, fun s t hs hst => ?_⟩)
  have hpos : 0 < t - s := by linarith [le_max_right N 1]
  simp only
  rw [le_div_iff₀ hpos]
  exact hN s t hs (le_trans (le_max_left N 1) hst)

private theorem lowerBohl_le_upperBohl {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) :
    lowerBohl D ≤ upperBohl D := by
  have := bohl_neBot
  exact liminf_le_limsup
    (isBoundedUnder_of_eventually_le ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).2))
    (isBoundedUnder_of_eventually_ge ((avg_bounded hB).mono fun q hq => (abs_le.1 hq).1))

/-! ### The dichotomy spectrum -/

-- For `ℓ` above the upper Bohl exponent the shifted equation contracts.
private theorem contracts_of_upperBohl_lt {D : ℝ → ℝ} (hD : Continuous D) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {ℓ : ℝ} (h : upperBohl D < ℓ) :
    ∃ K ≥ 1, ∃ α > 0, ∀ s t, 0 ≤ s → s ≤ t →
      exp (∫ r in s..t, (D r - ℓ)) ≤ K * exp (-(α * (t - s))) := by
  set a := (upperBohl D + ℓ) / 2
  obtain ⟨N, hN0, hN⟩ := upperBohl_lt_imp hB (show upperBohl D < a by simp only [a]; linarith)
  have hα : 0 < ℓ - a := by simp only [a]; linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 le_rfl)
  refine ⟨exp ((B + |ℓ| + (ℓ - a)) * N), one_le_exp (by positivity), ℓ - a, hα,
    fun s t hs hst => ?_⟩
  have hint : ∫ r in s..t, (D r - ℓ) = (∫ r in s..t, D r) - ℓ * (t - s) := by
    rw [intervalIntegral.integral_sub (hD.intervalIntegrable s t) intervalIntegrable_const]
    simp [mul_comm]
  rw [hint, ← exp_add]
  apply exp_le_exp.2
  rcases le_or_gt N (t - s) with hN' | hN'
  · have := hN s t hs hN'
    have : 0 ≤ (B + |ℓ| + (ℓ - a)) * N := by positivity
    nlinarith
  · have h1 := (abs_le.1 (abs_integral_le hB hs hst)).2
    have h2 : -(ℓ * (t - s)) ≤ |ℓ| * (t - s) := by
      have := neg_abs_le ℓ
      nlinarith
    have h3 : (B + |ℓ| + (ℓ - a)) * (t - s) ≤ (B + |ℓ| + (ℓ - a)) * N :=
      mul_le_mul_of_nonneg_left hN'.le (by positivity)
    nlinarith

-- For `ℓ` below the lower Bohl exponent the shifted equation expands.
private theorem expands_of_lt_lowerBohl {D : ℝ → ℝ} (hD : Continuous D) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {ℓ : ℝ} (h : ℓ < lowerBohl D) :
    ∃ L ≥ 1, ∃ η > 0, ∀ τ s, 0 ≤ τ → τ ≤ s →
      exp (∫ r in s..τ, (D r - ℓ)) ≤ L * exp (-(η * (s - τ))) := by
  set a := (lowerBohl D + ℓ) / 2
  obtain ⟨N, hN0, hN⟩ := lt_lowerBohl_imp hB (show a < lowerBohl D by simp only [a]; linarith)
  have hη : 0 < a - ℓ := by simp only [a]; linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 le_rfl)
  refine ⟨exp ((B + |ℓ| + (a - ℓ)) * N), one_le_exp (by positivity), a - ℓ, hη,
    fun τ s hτ hτs => ?_⟩
  have hint : ∫ r in s..τ, (D r - ℓ) = -((∫ r in τ..s, D r) - ℓ * (s - τ)) := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_sub
      (hD.intervalIntegrable τ s) intervalIntegrable_const]
    simp [mul_comm]
  rw [hint, ← exp_add]
  apply exp_le_exp.2
  rcases le_or_gt N (s - τ) with hN' | hN'
  · have := hN τ s hτ hN'
    have : 0 ≤ (B + |ℓ| + (a - ℓ)) * N := by positivity
    nlinarith
  · have h1 := (abs_le.1 (abs_integral_le hB hτ hτs)).1
    have h2 : ℓ * (s - τ) ≤ |ℓ| * (s - τ) :=
      mul_le_mul_of_nonneg_right (le_abs_self ℓ) (by linarith)
    have h3 : (B + |ℓ| + (a - ℓ)) * (s - τ) ≤ (B + |ℓ| + (a - ℓ)) * N :=
      mul_le_mul_of_nonneg_left hN'.le (by positivity)
    nlinarith

-- A contraction bound puts the upper Bohl exponent below the shift.
private theorem upperBohl_lt_of_contracts {D : ℝ → ℝ} (hD : Continuous D) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {ℓ K α : ℝ} (hα : 0 < α) (hK : 1 ≤ K)
    (h : ∀ s t, 0 ≤ s → s ≤ t → exp (∫ r in s..t, (D r - ℓ)) ≤ K * exp (-(α * (t - s)))) :
    upperBohl D < ℓ := by
  have hK0 : 0 < K := by linarith
  have hlog : 0 ≤ log K := log_nonneg hK
  refine lt_of_le_of_lt (upperBohl_le_of hB (a := ℓ - α / 2)
    ⟨2 * log K / α, fun s t hs hst => ?_⟩) (by linarith)
  have hst' : s ≤ t := by
    have : 0 ≤ 2 * log K / α := by positivity
    linarith
  have h1 := h s t hs hst'
  have hint : ∫ r in s..t, (D r - ℓ) = (∫ r in s..t, D r) - ℓ * (t - s) := by
    rw [intervalIntegral.integral_sub (hD.intervalIntegrable s t) intervalIntegrable_const]
    simp [mul_comm]
  rw [hint] at h1
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp, log_mul hK0.ne' (exp_pos _).ne', log_exp] at h2
  have h3 : 2 * log K ≤ α * (t - s) := by
    rw [div_le_iff₀ hα] at hst
    linarith
  nlinarith

-- An expansion bound puts the lower Bohl exponent above the shift.
private theorem lt_lowerBohl_of_expands {D : ℝ → ℝ} (hD : Continuous D) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {ℓ L η : ℝ} (hη : 0 < η) (hL : 1 ≤ L)
    (h : ∀ τ s, 0 ≤ τ → τ ≤ s → exp (∫ r in s..τ, (D r - ℓ)) ≤ L * exp (-(η * (s - τ)))) :
    ℓ < lowerBohl D := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ log L := log_nonneg hL
  refine lt_of_lt_of_le (by linarith : ℓ < ℓ + η / 2) (le_lowerBohl_of hB (a := ℓ + η / 2)
    ⟨2 * log L / η, fun s t hs hst => ?_⟩)
  have hst' : s ≤ t := by
    have : 0 ≤ 2 * log L / η := by positivity
    linarith
  have h1 := h s t hs hst'
  have hint : ∫ r in t..s, (D r - ℓ) = -((∫ r in s..t, D r) - ℓ * (t - s)) := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_sub
      (hD.intervalIntegrable s t) intervalIntegrable_const]
    simp [mul_comm]
  rw [hint] at h1
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp, log_mul hL0.ne' (exp_pos _).ne', log_exp] at h2
  have h3 : 2 * log L ≤ η * (t - s) := by
    rw [div_le_iff₀ hη] at hst
    linarith
  nlinarith

/-- **The dichotomy spectrum of a scalar equation is the interval of its Bohl exponents.** Let
$D : \mathbb R \to \mathbb R$ be continuous, and bounded on $[0, \infty)$, let $\beta^-(D)$ and
$\beta^+(D)$ be the lower and upper limits of $\frac{1}{t - s} \int_s^t D(r)\,dr$ over the pairs
$0 \le s < t$ as $t - s \to \infty$, and let $\Sigma(D)$ be the set of the $\ell \in \mathbb R$ for
which $x' = (D(t) - \ell) x$ has no exponential dichotomy on $[0, \infty)$, with
$\Phi(t, s) = \exp\bigl(\int_s^t D(r)\,dr\bigr)$: no $K \ge 1$ and $\alpha > 0$ with
$\Phi(t, s) e^{-\ell (t - s)} \le K e^{-\alpha (t - s)}$ for all $0 \le s \le t$, and no $L \ge 1$
and $\eta > 0$ with $\Phi(\tau, s) e^{-\ell (\tau - s)} \le L e^{-\eta (s - \tau)}$ for all
$0 \le \tau \le s$. Then $\beta^-(D) \le \beta^+(D)$ and $\Sigma(D) = [\beta^-(D), \beta^+(D)]$.

Source: G. Robledo and R. Bustamante, "Generalizing the Levins metapopulation model to time varying
colonization and extinction rates", arXiv:2504.20396v1 (2025), Appendix A, Proposition 1, stated
there for the difference $D = e - c$ of bounded continuous rates with its proof referred to [1] of
its bibliography (not read); the proof is derived here. -/
theorem dichotomySpectrum_eq_Icc {D : ℝ → ℝ} (hD : Continuous D) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |D t| ≤ B) :
    dichotomySpectrum D = Icc (lowerBohl D) (upperBohl D) ∧ lowerBohl D ≤ upperBohl D := by
  refine ⟨Set.ext fun ℓ => ⟨fun hℓ => ?_, fun hℓ => ?_⟩, lowerBohl_le_upperBohl hB⟩
  · by_contra hc
    rcases not_and_or.1 hc with h | h
    · exact hℓ (Or.inr (expands_of_lt_lowerBohl hD hB (lt_of_not_ge h)))
    · exact hℓ (Or.inl (contracts_of_upperBohl_lt hD hB (lt_of_not_ge h)))
  · rintro (⟨K, hK, α, hα, h⟩ | ⟨L, hL, η, hη, h⟩)
    · exact absurd hℓ.2 (not_le.2 (upperBohl_lt_of_contracts hD hB hα hK h))
    · exact absurd hℓ.1 (not_le.2 (lt_lowerBohl_of_expands hD hB hη hL h))

private theorem avg_const (d : ℝ) :
    (fun q : ℝ × ℝ => (∫ _r in q.1..q.2, d) / (q.2 - q.1)) =ᶠ[comap (fun q : ℝ × ℝ => q.2 - q.1)
      atTop ⊓ 𝓟 {q | 0 ≤ q.1}] fun _ => d := by
  refine eventually_bohl_iff.2 ⟨1, fun s t _ h => ?_⟩
  have : t - s ≠ 0 := by linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp

/-- **For constant rates the dichotomy spectrum is a point.** For a constant function $D \equiv d$,
the lower and upper limits of $\frac{1}{t - s} \int_s^t D(r)\,dr$ over the pairs $0 \le s < t$ as
$t - s \to \infty$ are both $d$, and the set of the $\ell \in \mathbb R$ for which
$x' = (d - \ell) x$ has no exponential dichotomy on $[0, \infty)$ is $\{d\}$; here
$x' = (d - \ell) x$ has an exponential dichotomy on $[0, \infty)$ when there are $K \ge 1$ and
$\alpha > 0$ with $e^{(d - \ell)(t - s)} \le K e^{-\alpha (t - s)}$ for all $0 \le s \le t$, or
$L \ge 1$ and $\eta > 0$ with $e^{(d - \ell)(\tau - s)} \le L e^{-\eta (s - \tau)}$ for all
$0 \le \tau \le s$.

Source: G. Robledo and R. Bustamante, "Generalizing the Levins metapopulation model to time varying
colonization and extinction rates", arXiv:2504.20396v1 (2025), Section 3.1, which states, for the
difference $D = e - c$ of the extinction and colonization rates, that the two Bohl exponents agree
when $D$ is constant; the statement for the dichotomy spectrum and the proof are derived here. -/
theorem dichotomySpectrum_const (d : ℝ) :
    lowerBohl (fun _ => d) = d ∧ upperBohl (fun _ => d) = d ∧
      dichotomySpectrum (fun _ => d) = {d} := by
  have := bohl_neBot
  have hl : lowerBohl (fun _ => d) = d := by
    rw [lowerBohl, liminf_congr (avg_const d), liminf_const]
  have hu : upperBohl (fun _ => d) = d := by
    rw [upperBohl, limsup_congr (avg_const d), limsup_const]
  refine ⟨hl, hu, ?_⟩
  rw [(dichotomySpectrum_eq_Icc (B := |d|) continuous_const (fun _ _ => le_rfl)).1, hl, hu,
    Icc_self]

/-! ### Solutions -/

section Solutions

variable {c e p : ℝ → ℝ}

-- A function with zero derivative on `[a, ∞)` is constant there.
private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a : ℝ} (hf : ∀ t, a ≤ t → HasDerivAt f 0 t)
    {t : ℝ} (ht : a ≤ t) : f t = f a :=
  constant_of_has_deriv_right_zero
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

private theorem continuous_clamp
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (c t * p t * (1 - p t) - e t * p t) t) :
    Continuous fun t => p (max t 0) := by
  have hpc : ContinuousOn p (Ici 0) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  exact hpc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

-- A solution with `p 0 > 0` stays positive: `p t = p 0 * exp (∫₀ᵗ (c (1 - p) - e))`.
private theorem solution_pos (hc : Continuous c) (he : Continuous e)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (c t * p t * (1 - p t) - e t * p t) t) (hp0 : 0 < p 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < p t := by
  set g : ℝ → ℝ := fun r => c r * (1 - p (max r 0)) - e r
  have hg : Continuous g := (hc.mul (continuous_const.sub (continuous_clamp hp))).sub he
  set F : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, g r
  have hF : ∀ x, HasDerivAt F (g x) x := fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hq : ∀ x, 0 ≤ x → HasDerivAt (fun y => p y * exp (-F y)) 0 x := by
    intro x hx
    have := (hp x hx).mul ((hF x).neg.exp)
    convert this using 1
    simp only [g, max_eq_left hx]
    ring
  have h := eq_of_hasDerivAt_zero hq ht
  simp only [F, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at h
  have : p t = p 0 * exp (F t) := by
    rw [← h, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [this]
  positivity

-- The variation-of-constants formula for `1 / p`, from any time `s ≥ 0`.
private theorem inv_solution_eq (hc : Continuous c) (he : Continuous e)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (c t * p t * (1 - p t) - e t * p t) t) (hp0 : 0 < p 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (p t)⁻¹ = exp (∫ r in s..t, (e r - c r)) * (p s)⁻¹ +
      ∫ r in s..t, exp (∫ q in r..t, (e q - c q)) * c r := by
  have hD : Continuous fun r => e r - c r := he.sub hc
  set φ : ℝ → ℝ := fun x => exp (∫ r in s..x, (e r - c r))
  have hφ : ∀ x, HasDerivAt φ (φ x * (e x - c x)) x := fun x =>
    ((hD.integral_hasStrictDerivAt s x).hasDerivAt).exp
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hφpos : ∀ x, 0 < φ x := fun x => exp_pos _
  set G : ℝ → ℝ := fun x => ∫ r in s..x, c r / φ r
  have hGc : Continuous fun r => c r / φ r := hc.div hφc fun r => (hφpos r).ne'
  have hG : ∀ x, HasDerivAt G (c x / φ x) x := fun x =>
    (hGc.integral_hasStrictDerivAt s x).hasDerivAt
  have hw : ∀ x, s ≤ x → HasDerivAt (fun y => (p y)⁻¹ / φ y - G y) 0 x := by
    intro x hx
    have hpx := solution_pos hc he hp hp0 (le_trans hs hx)
    have := (((hp x (le_trans hs hx)).inv hpx.ne').div (hφ x) (hφpos x).ne').sub (hG x)
    convert this using 1
    have h1 : p x ≠ 0 := hpx.ne'
    have h2 : φ x ≠ 0 := (hφpos x).ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h := eq_of_hasDerivAt_zero hw hst
  simp only [G, φ, intervalIntegral.integral_same, exp_zero, div_one, sub_zero] at h
  have hφt : φ t ≠ 0 := (hφpos t).ne'
  have key : (p t)⁻¹ = φ t * (p s)⁻¹ + φ t * G t := by
    have : (p t)⁻¹ / φ t = (p s)⁻¹ + G t := by linarith
    field_simp at this ⊢
    linarith
  rw [key]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [φ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable s r)
    (hD.intervalIntegrable r t), exp_add]
  have : exp (∫ q in s..r, (e q - c q)) ≠ 0 := (exp_pos _).ne'
  field_simp

private theorem continuous_flow {D : ℝ → ℝ} (hD : Continuous D) (t : ℝ) :
    Continuous fun r => exp (∫ q in r..t, D q) := by
  have h1 : Continuous fun r => ∫ q in t..r, D q :=
    continuous_iff_continuousAt.2 fun x =>
      (hD.integral_hasStrictDerivAt t x).hasDerivAt.continuousAt
  have h2 : (fun r => exp (∫ q in r..t, D q)) = fun r => exp (-∫ q in t..r, D q) := by
    funext r; rw [intervalIntegral.integral_symm]
  rw [h2]
  exact Real.continuous_exp.comp h1.neg

private theorem exp_integral_ge {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) : exp (-(B * (t - r))) ≤ exp (∫ q in r..t, D q) :=
  exp_le_exp.2 (by linarith [(abs_le.1 (abs_integral_le hB hr hrt)).1])

private theorem exp_integral_le {D : ℝ → ℝ} {B : ℝ} (hB : ∀ t, 0 ≤ t → |D t| ≤ B) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) : exp (∫ q in r..t, D q) ≤ exp (B * (t - r)) :=
  exp_le_exp.2 (abs_le.1 (abs_integral_le hB hr hrt)).2

-- If `1 / p` stays below `M` from time `T` on, the upper Bohl exponent of `e - c` is negative.
private theorem upperBohl_neg_of_bdd (hc : Continuous c) (he : Continuous e) {B cs : ℝ}
    (hcs : 0 < cs) (hcl : ∀ t, cs ≤ c t) (hDB : ∀ t, 0 ≤ t → |e t - c t| ≤ B)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (c t * p t * (1 - p t) - e t * p t) t) (hp0 : 0 < p 0)
    {T M : ℝ} (hT : 0 ≤ T) (hM : ∀ t, T ≤ t → (p t)⁻¹ ≤ M) :
    upperBohl (fun t => e t - c t) < 0 := by
  have hD : Continuous fun t => e t - c t := he.sub hc
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hDB 0 le_rfl)
  have hMpos : 0 < M := lt_of_lt_of_le (inv_pos.2 (solution_pos hc he hp hp0 hT)) (hM T le_rfl)
  set m := M / cs with hm
  have hm0 : 0 < m := div_pos hMpos hcs
  -- the integral of the flow from `s` to `t` is at most `m`
  have hA : ∀ s t, T ≤ s → s ≤ t → ∫ r in s..t, exp (∫ q in r..t, (e q - c q)) ≤ m := by
    intro s t hs hst
    have hinv := inv_solution_eq hc he hp hp0 (le_trans hT hs) hst
    have h1 : 0 ≤ exp (∫ r in s..t, (e r - c r)) * (p s)⁻¹ :=
      mul_nonneg (exp_pos _).le (inv_pos.2 (solution_pos hc he hp hp0 (le_trans hT hs))).le
    have h2 : ∫ r in s..t, exp (∫ q in r..t, (e q - c q)) * cs ≤
        ∫ r in s..t, exp (∫ q in r..t, (e q - c q)) * c r :=
      intervalIntegral.integral_mono_on hst
        (((continuous_flow hD t).mul continuous_const).intervalIntegrable s t)
        (((continuous_flow hD t).mul hc).intervalIntegrable s t) fun r _ =>
          mul_le_mul_of_nonneg_left (hcl r) (exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at h2
    have h3 := hM t (le_trans hs hst)
    rw [hm, le_div_iff₀ hcs]
    linarith
  -- the flow from `s` decays exponentially, at rate `1 / m`
  have hdecay : ∀ s t, T ≤ s → s ≤ t →
      ∫ r in s..t, (e r - c r) ≤ |log m| + B + 1 / m - (t - s) / m := by
    intro s t hs hst
    have hs0 : 0 ≤ s := le_trans hT hs
    rcases le_or_gt (t - s) 1 with h1 | h1
    · have := (abs_le.1 (abs_integral_le hDB hs0 hst)).2
      have : (t - s) / m ≤ 1 / m := div_le_div_of_nonneg_right h1 hm0.le
      have : B * (t - s) ≤ B := by nlinarith
      have := abs_nonneg (log m)
      linarith
    · set h : ℝ → ℝ := fun x => ∫ r in s..x, exp (∫ q in r..s, (e q - c q))
      have hh : ∀ x, HasDerivAt h (exp (∫ q in x..s, (e q - c q))) x := fun x =>
        ((continuous_flow hD s).integral_hasStrictDerivAt s x).hasDerivAt
      -- `exp (∫ₛˣ D) * h x` is the integral of the flow from `s` to `x`
      have hmul : ∀ x, s ≤ x → exp (∫ q in s..x, (e q - c q)) * h x ≤ m := by
        intro x hx
        have : exp (∫ q in s..x, (e q - c q)) * h x =
            ∫ r in s..x, exp (∫ q in r..x, (e q - c q)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r _ => ?_
          rw [← exp_add, add_comm, intervalIntegral.integral_add_adjacent_intervals
            (hD.intervalIntegrable r s) (hD.intervalIntegrable s x)]
        rw [this]
        exact hA s x hs hx
      have hle : ∀ x, s ≤ x → h x ≤ m * exp (∫ q in x..s, (e q - c q)) := by
        intro x hx
        have := hmul x hx
        have hinv : exp (∫ q in x..s, (e q - c q)) = (exp (∫ q in s..x, (e q - c q)))⁻¹ := by
          rw [← exp_neg, ← intervalIntegral.integral_symm]
        rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
        exact this
      set ψ : ℝ → ℝ := fun x => h x * exp (-((x - s) / m))
      have hψ : ∀ x, HasDerivAt ψ (exp (∫ q in x..s, (e q - c q)) * exp (-((x - s) / m)) +
          h x * (exp (-((x - s) / m)) * -(1 / m))) x := by
        intro x
        have hlin : HasDerivAt (fun y : ℝ => -((y - s) / m)) (-(1 / m)) x := by
          have := (((hasDerivAt_id x).sub_const s).div_const m).neg
          simp only [id] at this
          convert this using 1
        exact (hh x).mul hlin.exp
      have hmono : MonotoneOn ψ (Ici (s + 1)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun x _ => (hψ x).continuousAt.continuousWithinAt)
          (fun x _ => (hψ x).hasDerivWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have hx' : s ≤ x := by linarith [show s + 1 < x from hx]
        have := hle x hx'
        have : h x * (1 / m) ≤ exp (∫ q in x..s, (e q - c q)) := by
          rw [mul_one_div, div_le_iff₀ hm0]; linarith
        have he' := (exp_pos (-((x - s) / m))).le
        nlinarith
      have hψ1 : exp (-B) * exp (-(1 / m)) ≤ ψ (s + 1) := by
        simp only [ψ, h, add_sub_cancel_left]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have : ∫ r in s..(s + 1), exp (-B) ≤ ∫ r in s..(s + 1), exp (∫ q in r..s, (e q - c q)) :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            ((continuous_flow hD s).intervalIntegrable _ _) fun r hr => by
              rw [intervalIntegral.integral_symm]
              apply exp_le_exp.2
              have := (abs_le.1 (abs_integral_le hDB hs0 hr.1)).2
              nlinarith [hr.2]
        simpa using this
      have hψt := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith : s + 1 ≤ t)) (by linarith)
      have hht : exp (-B) * exp (-(1 / m)) * exp ((t - s) / m) ≤ h t := by
        have := le_trans hψ1 hψt
        simp only [ψ] at this
        calc exp (-B) * exp (-(1 / m)) * exp ((t - s) / m)
            ≤ h t * exp (-((t - s) / m)) * exp ((t - s) / m) :=
              mul_le_mul_of_nonneg_right this (exp_pos _).le
          _ = h t := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hmt := hmul t hst
      have hpos : 0 < exp (-B) * exp (-(1 / m)) * exp ((t - s) / m) := by positivity
      have hΦ : exp (∫ q in s..t, (e q - c q)) ≤
          m / (exp (-B) * exp (-(1 / m)) * exp ((t - s) / m)) := by
        rw [le_div_iff₀ hpos]
        calc exp (∫ q in s..t, (e q - c q)) * (exp (-B) * exp (-(1 / m)) * exp ((t - s) / m))
            ≤ exp (∫ q in s..t, (e q - c q)) * h t := mul_le_mul_of_nonneg_left hht (exp_pos _).le
          _ ≤ m := hmt
      have hlog := log_le_log (exp_pos _) hΦ
      rw [log_exp, log_div hm0.ne' hpos.ne', log_mul (by positivity) (exp_pos _).ne',
        log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp, log_exp] at hlog
      have := le_abs_self (log m)
      linarith
  -- from all starting times `s ≥ 0`
  set C := B * T + (|log m| + B + 1 / m) + T / m
  have hC0 : 0 ≤ C := by positivity
  have hall : ∀ s t, 0 ≤ s → T ≤ t → s ≤ t → ∫ r in s..t, (e r - c r) ≤ C - (t - s) / m := by
    intro s t hs hTt hst
    rcases le_or_gt T s with hTs | hTs
    · have := hdecay s t hTs hst
      have : 0 ≤ B * T + T / m := by positivity
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable s T)
        (hD.intervalIntegrable T t)]
      have h1 := (abs_le.1 (abs_integral_le hDB hs hTs.le)).2
      have h2 := hdecay T t le_rfl hTt
      have h3 : B * (T - s) ≤ B * T := by nlinarith
      have h4 : -((t - T) / m) ≤ -((t - s) / m) + T / m := by
        have : (t - s) / m - T / m ≤ (t - T) / m := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) hm0.le
        linarith
      linarith
  refine lt_of_le_of_lt (upperBohl_le_of hDB (a := -(1 / (2 * m)))
    ⟨max T (2 * m * C), fun s t hs hst => ?_⟩) (by
      have : 0 < 1 / (2 * m) := by positivity
      linarith)
  have hTt : T ≤ t := by linarith [le_max_left T (2 * m * C)]
  have hst' : s ≤ t := by linarith [le_max_left T (2 * m * C)]
  have h1 := hall s t hs hTt hst'
  have h2 : 2 * m * C ≤ t - s := le_trans (le_max_right _ _) hst
  have h3 : C ≤ (t - s) / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : (t - s) / m = 2 * ((t - s) / (2 * m)) := by field_simp
  have h5 : -(1 / (2 * m)) * (t - s) = -((t - s) / (2 * m)) := by ring
  linarith

/-- **Solution formula and persistence–extinction trichotomy of the time-varying Levins model.** Let
$c, e : \mathbb R \to \mathbb R$ be continuous, with $c_* \le c(t) \le B$ and $|e(t)| \le B$ for all
$t$, for some $c_* > 0$ and $B$, and let $p$ solve $p'(t) = c(t) p(t) (1 - p(t)) - e(t) p(t)$ for
$t \ge 0$, with $p(0) > 0$. Let $\mathcal D(t) = e(t) - c(t)$,
$\Phi(t, s) = \exp\bigl(\int_s^t \mathcal D(r)\,dr\bigr)$ and $I(t) = \int_0^t \Phi(t, s) c(s)\,ds$,
and let $\beta^-(\mathcal D)$ and $\beta^+(\mathcal D)$ be the lower and upper limits of
$\frac{1}{t - s} \int_s^t \mathcal D(r)\,dr$ over the pairs $0 \le s < t$ as $t - s \to \infty$.
Then:

- for every $t \ge 0$, $p(t) = 1 / \bigl(\Phi(t, 0)/p(0) + I(t)\bigr)$;
- if $\beta^+(\mathcal D) < 0$, there are $K, \alpha > 0$ with
  $|1/p(t) - I(t)| \le K e^{-\alpha t}$ for all $t \ge 0$, $p(t)$ is asymptotically equivalent to
  $1/I(t)$ as $t \to \infty$, and $p(t) - 1/I(t) \to 0$ as $t \to \infty$;
- if $\beta^-(\mathcal D) > 0$, there are $L \ge 1$ and $\eta > 0$ with $p(t) \le L e^{-\eta t}$
  for all $t \ge 0$;
- if $0 \in [\beta^-(\mathcal D), \beta^+(\mathcal D)]$, then $\liminf_{t \to \infty} p(t) = 0$.

Source: G. Robledo and R. Bustamante, "Generalizing the Levins metapopulation model to time varying
colonization and extinction rates", arXiv:2504.20396v1 (2025), Appendix A, Theorem 1, and
Appendix B, Theorem 2, stated there for the model (2.4) with bounded, continuous and positive rates,
under (2.5) of Section 2.2, $\inf_{t \ge 0} c(t) \ge c_* > 0$; here $e$ may take either sign, and
the asymptotic equivalence, the limit of $p - 1/I$ and the proofs are derived here, those of the
formula and of the first two cases along the source's route. -/
theorem solution_formula_and_trichotomy {B cs : ℝ} (hc : Continuous c) (he : Continuous e)
    (hcs : 0 < cs) (hcl : ∀ t, cs ≤ c t) (hcu : ∀ t, c t ≤ B) (heb : ∀ t, |e t| ≤ B)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (balance (c t) (e t) (p t)) t) (hp0 : 0 < p 0) :
    let D : ℝ → ℝ := fun t => e t - c t
    let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, exp (∫ r in s..t, D r) * c s
    (∀ t, 0 ≤ t → p t = 1 / (exp (∫ r in (0 : ℝ)..t, D r) / p 0 + I t)) ∧
    (upperBohl D < 0 →
      (∃ K > 0, ∃ α > 0, ∀ t, 0 ≤ t → |1 / p t - I t| ≤ K * exp (-(α * t))) ∧
        (p ~[atTop] fun t => 1 / I t) ∧ Tendsto (fun t => p t - 1 / I t) atTop (𝓝 0)) ∧
    (0 < lowerBohl D → ∃ L ≥ 1, ∃ η > 0, ∀ t, 0 ≤ t → p t ≤ L * exp (-(η * t))) ∧
    (0 ∈ Icc (lowerBohl D) (upperBohl D) → liminf p atTop = 0) := by
  intro D I
  have hD : Continuous D := he.sub hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_trans hcs.le (hcl t)
  have hDB : ∀ t, |D t| ≤ 2 * B := fun t => by
    have h1 := abs_sub (e t) (c t)
    rw [abs_of_nonneg (hc0 t)] at h1
    simp only [D]
    linarith [heb t, hcu t]
  have hDB' : ∀ t, 0 ≤ t → |D t| ≤ 2 * B := fun t _ => hDB t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (heb 0)
  have hpos : ∀ t, 0 ≤ t → 0 < p t := fun t ht => solution_pos hc he hp hp0 ht
  have hinv : ∀ t, 0 ≤ t → (p t)⁻¹ = exp (∫ r in (0 : ℝ)..t, D r) * (p 0)⁻¹ + I t :=
    fun t ht => inv_solution_eq hc he hp hp0 le_rfl ht
  have hI0 : ∀ t, 0 ≤ t → 0 ≤ I t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun r _ => mul_nonneg (exp_pos _).le (hc0 r)
  refine ⟨fun t ht => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- the solution formula
    rw [← inv_inv (p t), hinv t ht, one_div, div_eq_mul_inv]
  · -- colonization dominates
    obtain ⟨K, hK, α, hα, hKα⟩ := contracts_of_upperBohl_lt hD hDB' (ℓ := 0) h
    have hΦ : ∀ t, 0 ≤ t → exp (∫ r in (0 : ℝ)..t, D r) ≤ K * exp (-(α * t)) := fun t ht => by
      simpa using hKα 0 t le_rfl ht
    have herr : ∀ t, 0 ≤ t → |1 / p t - I t| ≤ K / p 0 * exp (-(α * t)) := by
      intro t ht
      rw [one_div, hinv t ht, add_sub_cancel_right, abs_of_nonneg (by positivity)]
      calc exp (∫ r in (0 : ℝ)..t, D r) * (p 0)⁻¹ ≤ K * exp (-(α * t)) * (p 0)⁻¹ :=
            mul_le_mul_of_nonneg_right (hΦ t ht) (by positivity)
        _ = K / p 0 * exp (-(α * t)) := by ring
    refine ⟨⟨K / p 0, by positivity, α, hα, herr⟩, ?_⟩
    -- `I` stays above `cs * exp (-(2 B))` from time `1` on
    have hIlow : ∀ t, 1 ≤ t → cs * exp (-(2 * B)) ≤ I t := by
      intro t ht
      have hint : ∀ a b : ℝ,
          IntervalIntegrable (fun r => exp (∫ q in r..t, D q) * c r) volume a b :=
        fun a b => ((continuous_flow hD t).mul hc).intervalIntegrable a b
      simp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (t - 1)) (hint (t - 1) t)]
      have h1 : 0 ≤ ∫ r in (0 : ℝ)..(t - 1), exp (∫ q in r..t, D q) * c r :=
        intervalIntegral.integral_nonneg (by linarith) fun r _ => mul_nonneg (exp_pos _).le (hc0 r)
      have h2 : ∫ r in (t - 1)..t, cs * exp (-(2 * B)) ≤
          ∫ r in (t - 1)..t, exp (∫ q in r..t, D q) * c r :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _)
          fun r hr => by
            have h3 := exp_integral_ge hDB' (by linarith [hr.1]) hr.2
            have h4 : exp (-(2 * B)) ≤ exp (-(2 * B * (t - r))) :=
              exp_le_exp.2 (by nlinarith [hr.1])
            rw [mul_comm]
            exact mul_le_mul (le_trans h4 h3) (hcl r) hcs.le (exp_pos _).le
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at h2
      linarith
    have hm0 : 0 < cs * exp (-(2 * B)) := by positivity
    refine ⟨?_, ?_⟩
    · apply isEquivalent_of_tendsto_one
      -- `p t * I t - 1` is at most `K / p 0 * exp (-(α t)) / (cs exp (-(2 B)))` in absolute value
      have hlim :
          Tendsto (fun t => K / p 0 * exp (-(α * t)) / (cs * exp (-(2 * B)))) atTop (𝓝 0) := by
        have : Tendsto (fun t => exp (-(α * t))) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
        simpa using (this.const_mul (K / p 0)).div_const (cs * exp (-(2 * B)))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (0 : ℝ) ≤ t := by linarith
      have hIt := hIlow t ht
      have hIpos : 0 < I t := lt_of_lt_of_le hm0 hIt
      have hpt := hpos t ht0
      have he1 := herr t ht0
      simp only [Pi.div_apply, Real.norm_eq_abs]
      have hsplit : p t / (1 / I t) - 1 = -(p t) * (1 / p t - I t) := by
        field_simp
        ring
      rw [hsplit, abs_mul, abs_neg, abs_of_pos hpt]
      -- `p t ≤ 1 / I t ≤ 1 / (cs exp (-(2 B)))`
      have hpI : p t ≤ 1 / (cs * exp (-(2 * B))) := by
        have hΦ0 := mul_pos (exp_pos (∫ r in (0 : ℝ)..t, D r)) (inv_pos.2 hp0)
        have h1 : I t ≤ (p t)⁻¹ := by rw [hinv t ht0]; linarith
        have h2 : cs * exp (-(2 * B)) ≤ (p t)⁻¹ := le_trans hIt h1
        rw [le_div_iff₀ hm0]
        calc p t * (cs * exp (-(2 * B))) ≤ p t * (p t)⁻¹ := mul_le_mul_of_nonneg_left h2 hpt.le
          _ = 1 := mul_inv_cancel₀ hpt.ne'
      calc p t * |1 / p t - I t| ≤ 1 / (cs * exp (-(2 * B))) * (K / p 0 * exp (-(α * t))) :=
            mul_le_mul hpI he1 (abs_nonneg _) (by positivity)
        _ = K / p 0 * exp (-(α * t)) / (cs * exp (-(2 * B))) := by ring
    · -- the difference `p t - 1 / I t` is at most the error divided by `(cs exp (-(2 B)))²`
      have hlim : Tendsto (fun t => K / p 0 * exp (-(α * t)) /
          (cs * exp (-(2 * B)) * (cs * exp (-(2 * B))))) atTop (𝓝 0) := by
        have : Tendsto (fun t => exp (-(α * t))) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
        simpa using (this.const_mul (K / p 0)).div_const _
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (0 : ℝ) ≤ t := by linarith
      have hIt := hIlow t ht
      have hIpos : 0 < I t := lt_of_lt_of_le hm0 hIt
      have hpt := hpos t ht0
      have he1 := herr t ht0
      have hsplit : p t - 1 / I t = -(p t) * (1 / p t - I t) / I t := by
        field_simp
        ring
      have hpI : p t ≤ 1 / (cs * exp (-(2 * B))) := by
        have hΦ0 := mul_pos (exp_pos (∫ r in (0 : ℝ)..t, D r)) (inv_pos.2 hp0)
        have h1 : I t ≤ (p t)⁻¹ := by rw [hinv t ht0]; linarith
        have h2 : cs * exp (-(2 * B)) ≤ (p t)⁻¹ := le_trans hIt h1
        rw [le_div_iff₀ hm0]
        calc p t * (cs * exp (-(2 * B))) ≤ p t * (p t)⁻¹ := mul_le_mul_of_nonneg_left h2 hpt.le
          _ = 1 := mul_inv_cancel₀ hpt.ne'
      rw [hsplit, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hpt, abs_of_pos hIpos,
        div_le_div_iff₀ hIpos (by positivity)]
      calc p t * |1 / p t - I t| * (cs * exp (-(2 * B)) * (cs * exp (-(2 * B))))
          ≤ 1 / (cs * exp (-(2 * B))) * (K / p 0 * exp (-(α * t))) *
              (cs * exp (-(2 * B)) * (cs * exp (-(2 * B)))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hpI he1 (abs_nonneg _) (by positivity))
              (by positivity)
        _ = K / p 0 * exp (-(α * t)) * (cs * exp (-(2 * B))) := by
            field_simp
        _ ≤ K / p 0 * exp (-(α * t)) * I t :=
            mul_le_mul_of_nonneg_left hIt (by positivity)
  · -- extinction dominates
    obtain ⟨L, hL, η, hη, hLη⟩ := expands_of_lt_lowerBohl hD hDB' (ℓ := 0) h
    refine ⟨max 1 (L * p 0), le_max_left _ _, η, hη, fun t ht => ?_⟩
    have h1 : exp (∫ r in t..0, D r) ≤ L * exp (-(η * t)) := by simpa using hLη 0 t le_rfl ht
    have hpt := hpos t ht
    have h2 : exp (∫ r in (0 : ℝ)..t, D r) * (p 0)⁻¹ ≤ (p t)⁻¹ := by
      rw [hinv t ht]; linarith [hI0 t ht]
    have h3 : p t ≤ p 0 * exp (∫ r in t..0, D r) := by
      have hX : 0 < exp (∫ r in (0 : ℝ)..t, D r) * (p 0)⁻¹ := by positivity
      have h4 := (le_inv_comm₀ hX hpt).1 h2
      rw [mul_inv, inv_inv] at h4
      rw [intervalIntegral.integral_symm, exp_neg, mul_comm]
      exact h4
    calc p t ≤ p 0 * exp (∫ r in t..0, D r) := h3
      _ ≤ p 0 * (L * exp (-(η * t))) := mul_le_mul_of_nonneg_left h1 hp0.le
      _ = L * p 0 * exp (-(η * t)) := by ring
      _ ≤ max 1 (L * p 0) * exp (-(η * t)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  · -- neither dominates
    have hfreq : ∀ ε > 0, ∃ᶠ t in atTop, p t ≤ ε := by
      intro ε hε
      by_contra hcon
      rw [not_frequently] at hcon
      obtain ⟨T, hT⟩ := eventually_atTop.1 hcon
      have hneg := upperBohl_neg_of_bdd hc he hcs hcl hDB' hp hp0 (T := max T 0) (M := 1 / ε)
        (le_max_right _ _) fun t ht => by
          have hpt := hpos t (le_trans (le_max_right _ _) ht)
          have := lt_of_not_ge (hT t (le_trans (le_max_left _ _) ht))
          rw [one_div]
          exact (inv_le_inv₀ hpt hε).2 this.le
      exact absurd h.2 (not_le.2 hneg)
    have hbdd : IsBoundedUnder (· ≥ ·) atTop p :=
      isBoundedUnder_of_eventually_ge (a := 0)
        ((eventually_ge_atTop 0).mono fun t ht => (hpos t ht).le)
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop p := by
      refine ⟨1, fun a ha => ?_⟩
      obtain ⟨t, ht1, ht2⟩ := ((hfreq 1 one_pos).and_eventually ha).exists
      exact le_trans ht2 ht1
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_liminf_of_le hcobdd
      ((eventually_ge_atTop 0).mono fun t ht => (hpos t ht).le))
    rw [zero_add]
    exact liminf_le_of_frequently_le (hfreq ε hε) hbdd

end Solutions

end Domains.Biology.Ecology.LevinsTimeVarying
