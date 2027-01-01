/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.PeriodicBounds
public import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Alternating derivatives for a product of four L-functions

For two quadratic characters the negative logarithmic derivative of the product
of zeta and the three associated L-functions has nonnegative Dirichlet coefficients.
The product rule transfers the alternating signs of its derivatives to the product
itself after normalization at a real point to the right of one.
-/

open Complex Filter Finset ArithmeticFunction
open scoped ComplexOrder Topology LSeries.notation
noncomputable section

namespace DirichletCharacter

variable {m q : ℕ}

/-- At any natural levels $m,q$, the product character at $\operatorname{lcm}(m,q)$ evaluates
on every natural number as the product of the two values. This extends
`changeLevel_eq_cast_of_dvd` on units to the product, including at nonunits. -/
public lemma mul_apply_natCast (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    (n : ℕ) : χ.mul ψ n = χ n * ψ n := by
  by_cases h : IsUnit (n : ZMod (m.lcm q))
  · have lift {r : ℕ} (θ : DirichletCharacter ℂ r) (hr : r ∣ m.lcm q) :
        changeLevel hr θ n = θ n := by
      have e := θ.changeLevel_eq_cast_of_dvd hr h.unit
      rwa [h.unit_spec, ZMod.cast_natCast hr] at e
    rw [DirichletCharacter.mul, MulChar.mul_apply, lift, lift]
  · rw [MulChar.map_nonunit _ h]
    by_cases hm : IsUnit (n : ZMod m)
    · have hq : ¬ IsUnit (n : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime] at h hm ⊢
        exact fun hq ↦ h ((hm.mul_right hq).of_dvd_right (Nat.lcm_dvd_mul m q))
      rw [ψ.map_nonunit hq, mul_zero]
    · rw [χ.map_nonunit hm, zero_mul]

private lemma quadratic_add_one_nonneg {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    (n : ℕ) : 0 ≤ 1 + χ n := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (n : ZMod q) with h | h | h <;>
    rw [h] <;> simp [Complex.nonneg_iff]

variable [NeZero m] [NeZero q] [NeZero (m.lcm q)]

/-- For characters $χ,ψ$ of positive levels $m,q$, multiply zeta by the $L$-functions of $χ$,
$ψ$, and their product character at level $\operatorname{lcm}(m,q)$. -/
@[expose] public def fourProduct (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q) :
    ℂ → ℂ := riemannZeta * χ.LFunction * ψ.LFunction * (χ.mul ψ).LFunction

private abbrev coeff (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  ↗vonMangoldt + ↗χ * ↗vonMangoldt + ↗ψ * ↗vonMangoldt + ↗(χ.mul ψ) * ↗vonMangoldt

omit [NeZero m] [NeZero q] [NeZero (m.lcm q)] in
private lemma coeff_nonneg {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) : 0 ≤ coeff χ ψ := by
  intro n
  have hΛ : 0 ≤ (vonMangoldt n : ℂ) := zero_le_real.mpr vonMangoldt_nonneg
  simp only [Pi.zero_apply, coeff, Pi.add_apply, Pi.mul_apply, mul_apply_natCast]
  convert mul_nonneg (mul_nonneg (quadratic_add_one_nonneg hχ n)
    (quadratic_add_one_nonneg hψ n)) hΛ using 1
  ring

omit [NeZero m] [NeZero q] [NeZero (m.lcm q)] in
private lemma coeff_summable (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coeff χ ψ) s :=
  (((LSeriesSummable_vonMangoldt hs).add (χ.LSeriesSummable_twist_vonMangoldt hs)).add
    (ψ.LSeriesSummable_twist_vonMangoldt hs)).add ((χ.mul ψ).LSeriesSummable_twist_vonMangoldt hs)

/-- For a character of positive level and $\Re s>1$, express `LSeries_twist_vonMangoldt_eq` in
terms of the logarithmic derivative of the continued $L$-function using
`deriv_LFunction_eq_deriv_LSeries`. -/
private lemma twist_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs : 1 < s.re) : LSeries (↗χ * ↗vonMangoldt) s = -logDeriv χ.LFunction s := by
  rw [χ.LSeries_twist_vonMangoldt_eq hs, logDeriv_apply,
    χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs, neg_div]

public lemma fourProduct_ne_zero (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : fourProduct χ ψ s ≠ 0 := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
    (χ.LFunction_ne_zero_of_one_le_re (.inr h) hs.le))
    (ψ.LFunction_ne_zero_of_one_le_re (.inr h) hs.le))
    ((χ.mul ψ).LFunction_ne_zero_of_one_le_re (.inr h) hs.le)

public lemma analyticAt_fourProduct (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (fourProduct χ ψ) s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  exact (((differentiableAt_riemannZeta hz).mul (χ.differentiableAt_LFunction z (.inl hz))).mul
    (ψ.differentiableAt_LFunction z (.inl hz))).mul
    ((χ.mul ψ).differentiableAt_LFunction z (.inl hz))

private lemma log_fourProduct (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries (coeff χ ψ) s = -logDeriv (fourProduct χ ψ) s := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  have hn {r : ℕ} [NeZero r] (θ : DirichletCharacter ℂ r) :=
    θ.LFunction_ne_zero_of_one_le_re (.inr h) hs.le
  have hd {r : ℕ} [NeZero r] (θ : DirichletCharacter ℂ r) :=
    θ.differentiableAt_LFunction s (.inl h)
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have dz := differentiableAt_riemannZeta h
  have h₀ := LSeriesSummable_vonMangoldt hs
  have h₁ := χ.LSeriesSummable_twist_vonMangoldt hs
  have h₂ := ψ.LSeriesSummable_twist_vonMangoldt hs
  have h₃ := (χ.mul ψ).LSeriesSummable_twist_vonMangoldt hs
  unfold coeff fourProduct
  rw [LSeries_add ((h₀.add h₁).add h₂) h₃, LSeries_add (h₀.add h₁) h₂, LSeries_add h₀ h₁,
    twist_eq χ hs, twist_eq ψ hs, twist_eq (χ.mul ψ) hs,
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_mul (f := riemannZeta * χ.LFunction * ψ.LFunction) s
      (mul_ne_zero (mul_ne_zero hz (hn χ)) (hn ψ)) (hn (χ.mul ψ))
      ((dz.mul (hd χ)).mul (hd ψ)) (hd (χ.mul ψ)),
    logDeriv_mul (f := riemannZeta * χ.LFunction) s (mul_ne_zero hz (hn χ)) (hn ψ)
      (dz.mul (hd χ)) (hd ψ),
    logDeriv_mul s hz (hn χ) dz (hd χ), logDeriv_apply riemannZeta]
  ring

private lemma alternating_of_log {F g : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ F w)
    (hg : AnalyticAt ℂ g w) (h : deriv F =ᶠ[𝓝 w] -(F * g)) (hw : F w ≠ 0)
    (hpos : ∀ n, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n g w) (n : ℕ) :
    0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F w / F w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hw]
    | succ n =>
      rw [iteratedDeriv_succ', h.iteratedDeriv_eq n, iteratedDeriv_neg,
        iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Finset.sum_div]
      apply Finset.sum_nonneg
      intro i hi
      have hi' := mem_range.mp hi
      have hchoose : 0 ≤ (n.choose i : ℂ) := Nat.cast_nonneg _
      convert mul_nonneg hchoose (mul_nonneg (ih i hi') (hpos (n - i))) using 1
      have hpow : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ i * (-1 : ℂ) ^ (n - i) * -1 := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi'), pow_succ]
      rw [hpow]
      ring

/-- For characters $χ,ψ$ of positive levels $m,q$ with $χ^2=ψ^2=1$, let $F$ be `fourProduct`
using the product character at level $\operatorname{lcm}(m,q)$. For every real $x>1$ and
integer $n ≥ 0$, $(-1)^n F^{(n)}(x)/F(x)$ is real and nonnegative. -/
public theorem fourProduct_alternating {χ : DirichletCharacter ℂ m}
    {ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    {x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (fourProduct χ ψ) x / fourProduct χ ψ x := by
  have hw : 1 < (x : ℂ).re := hx
  have ha : LSeries.abscissaOfAbsConv (coeff χ ψ) < (x : EReal) := by
    obtain ⟨y, hy, hyx⟩ := exists_between hx
    refine (coeff_summable χ ψ (s := y) hy).abscissaOfAbsConv_le.trans_lt ?_
    exact_mod_cast hyx
  refine alternating_of_log (analyticAt_fourProduct χ ψ (by exact_mod_cast hx.ne'))
    (LSeries_analyticOnNhd _ _ ha) ?_ (fourProduct_ne_zero χ ψ hw)
    (LSeries.iteratedDeriv_alternating (coeff_nonneg hχ hψ) ha) n
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with s hs
  rw [Pi.neg_apply, Pi.mul_apply, log_fourProduct χ ψ hs, logDeriv_apply]
  have hne := fourProduct_ne_zero χ ψ hs
  field_simp

end DirichletCharacter
