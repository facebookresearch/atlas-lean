/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.SiegelWalfisz.StripBounds
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Siegel's theorem

We prove Siegel's theorem: for every `ε > 0` there is a constant `c > 0` with
`c * q ^ (-ε) ≤ ‖L(1, χ)‖` for every non-principal Dirichlet character `χ` modulo `q ≥ 1` with
`χ ^ 2 = 1`. The proof does not compute `c`.

The proof follows the method of Goldfeld's note (cited below); the details, the constants and
the auxiliary characters are derived here. For real characters `χ₁, χ₂` with non-principal
product `ψ`, let `F = ζ L(·, χ₁) L(·, χ₂) L(·, ψ)` and `λ = L(1, χ₁) L(1, χ₂) L(1, ψ)`.

* For `Re s > 1`, `F = exp P` where `P` is an `L`-series with nonnegative coefficients
  (built from the Euler-product identities in Mathlib), so the Taylor coefficients of `F` at `2`
  alternate in sign, and `F(2) ≥ 1`.
* `G = F - λ / (s - 1)` extends to an entire function, bounded polynomially in the moduli on the
  circle `|s - 2| = 3/2`; the Cauchy estimates control its Taylor coefficients.
* Summing the Taylor series of `G` at a real `σ ∈ [7/8, 1)` gives the key lower bound of the
  method, in the form `Re F(σ) ≥ 1/2 - C λ (q₁ q₂) ^ (8 (1 - σ)) / (1 - σ)` (`goldfeld`).

Siegel's theorem then follows by distinguishing whether some real character has a real zero
close to `1` (the lower bound at that zero), or none has (the lower bound at `1 - δ`, where
`F < 0` since `ζ < 0` and the three `L`-values are positive). Two fixed characters modulo `4`
and `8` handle characters whose product with the auxiliary character is principal.

## Main results

* `siegel`: Siegel's theorem.

## References

* [C. L. Siegel, *Über die Classenzahl quadratischer Zahlkörper*][siegel1935classenzahl]
* [D. M. Goldfeld, *A simple proof of Siegel's theorem*][goldfeld1974siegel]
* [H. Davenport, *Multiplicative Number Theory* (Chapter 21)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open scoped ComplexOrder
open Filter Topology Metric

variable {q₁ q₂ N : ℕ} [NeZero q₁] [NeZero q₂] [NeZero N]

private lemma exp_comp_alternating {P : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    (hP : DifferentiableOn ℂ P U) (h : ∀ n, 0 ≤ (-1) ^ n * iteratedDeriv n P x) (n : ℕ) :
    0 ≤ (-1) ^ n * iteratedDeriv n (fun s => exp (P s)) x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hA : AnalyticAt ℂ P x := hP.analyticAt (hU.mem_nhds hx)
  rcases n with _ | n
  · simp only [pow_zero, one_mul, iteratedDeriv_zero]
    have h0 := h 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
    rw [eq_re_of_ofReal_le h0, ← ofReal_exp]
    exact_mod_cast (Real.exp_pos _).le
  · have hderiv : deriv (fun s => exp (P s)) =ᶠ[nhds x] (deriv P * fun s => exp (P s)) := by
      filter_upwards [hU.mem_nhds hx] with s hs
      have := ((hP.differentiableAt (hU.mem_nhds hs)).hasDerivAt.cexp).deriv
      rw [this]; simp [mul_comm]
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq,
      iteratedDeriv_mul (g := fun s => exp (P s)) hA.deriv.contDiffAt
      (hA.cexp).contDiffAt, Finset.mul_sum]
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : ((-1 : ℂ) ^ (n + 1)) = (-1) ^ (i + 1) * (-1) ^ (n - i) := by
      rw [← pow_add]; congr 1; omega
    have h1 := h (i + 1)
    rw [iteratedDeriv_succ'] at h1
    have h2 := ih (n - i) (by omega)
    calc (0 : ℂ) ≤ (n.choose i : ℂ) * (((-1) ^ (i + 1) * iteratedDeriv i (deriv P) x) *
        ((-1) ^ (n - i) * iteratedDeriv (n - i) (fun s => exp (P s)) x)) :=
          mul_nonneg (by exact_mod_cast Nat.zero_le _) (mul_nonneg h1 h2)
      _ = _ := by rw [e]; ring

private lemma vml_nonneg (n : ℕ) : 0 ≤ Λ n / Real.log n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

private lemma vml_le_one (n : ℕ) : Λ n / Real.log n ≤ 1 :=
  div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)

/-- `χ(n)Λ(n)/log n`. -/
private noncomputable def lamC {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * Λ n / Real.log n

private lemma lamC_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    lamC χ n = χ n * ((Λ n / Real.log n : ℝ) : ℂ) := by
  simp only [lamC, ofReal_div]; ring

private lemma lamC_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (lamC χ) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
  rw [lamC_eq, norm_mul, Complex.norm_of_nonneg (vml_nonneg n)]
  exact (mul_le_mul (χ.norm_le_one _) (vml_le_one n) (vml_nonneg n) zero_le_one).trans
    (by norm_num)

private lemma lam0_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (Λ n / Real.log n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
  rw [← ofReal_div, Complex.norm_of_nonneg (vml_nonneg n)]
  exact vml_le_one n

private lemma real_char_cases {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr hχ n

private lemma one_add_real_char_nonneg {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    (n : ℕ) :
    0 ≤ 1 + χ n := by
  rcases real_char_cases hχ n with h | h | h <;> rw [h] <;> norm_num


/-- The product `ζ(s) L(s, χ₁) L(s, χ₂) L(s, ψ)`. -/
private noncomputable def Fg (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  riemannZeta s * LFunction χ₁ s * LFunction χ₂ s * LFunction ψ s

/-- The coefficients of `log F`. -/
private noncomputable def cg (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  (fun n : ℕ => (Λ n / Real.log n : ℂ)) + lamC χ₁ + lamC χ₂ + lamC ψ

omit [NeZero q₁] [NeZero q₂] [NeZero N] in
private lemma cg_summable (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (cg χ₁ χ₂ ψ) s :=
  (((lam0_summable hs).add (lamC_summable χ₁ hs)).add (lamC_summable χ₂ hs)).add
    (lamC_summable ψ hs)

private lemma Fg_eq_exp (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Fg χ₁ χ₂ ψ s = exp (LSeries (cg χ₁ χ₂ ψ) s) := by
  rw [cg, LSeries_add (((lam0_summable hs).add (lamC_summable χ₁ hs)).add (lamC_summable χ₂ hs))
    (lamC_summable ψ hs), LSeries_add ((lam0_summable hs).add (lamC_summable χ₁ hs))
    (lamC_summable χ₂ hs), LSeries_add (lam0_summable hs) (lamC_summable χ₁ hs),
    exp_add, exp_add, exp_add, riemannZeta_eq_exp_LSeries hs]
  have e : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      exp (LSeries (lamC χ) s) = LFunction χ s := fun χ => by
    rw [LFunction_eq_LSeries _ hs]; exact LSeries_eq_exp_LSeries χ hs
  simp only [Fg, e]

omit [NeZero q₁] [NeZero q₂] [NeZero N] in
private lemma cg_nonneg {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    {ψ : DirichletCharacter ℂ N} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1)
    (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n) : 0 ≤ cg χ₁ χ₂ ψ := by
  intro n
  have : cg χ₁ χ₂ ψ n = ((Λ n / Real.log n : ℝ) : ℂ) * ((1 + χ₁ n) * (1 + χ₂ n)) := by
    simp only [cg, Pi.add_apply, lamC_eq, hψ, ofReal_div]; ring
  rw [Pi.zero_apply, this]
  exact mul_nonneg (Complex.zero_le_real.mpr (vml_nonneg n))
    (mul_nonneg (one_add_real_char_nonneg h₁ n) (one_add_real_char_nonneg h₂ n))

omit [NeZero q₁] [NeZero q₂] [NeZero N] in
private lemma cg_abscissa (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) : LSeries.abscissaOfAbsConv (cg χ₁ χ₂ ψ) < (2 : ℝ) := by
  refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (x := 1) fun y hy => cg_summable χ₁ χ₂ ψ (by simpa using hy)) ?_
  exact_mod_cast (by norm_num : (1 : ℝ) < 2)

/-- Signs of the Taylor coefficients of `F` at `2`. -/
private theorem Fg_iteratedDeriv_alternating {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} {ψ : DirichletCharacter ℂ N} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n) (n : ℕ) :
    0 ≤ (-1) ^ n * iteratedDeriv n (Fg χ₁ χ₂ ψ) 2 := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hEq : Set.EqOn (Fg χ₁ χ₂ ψ) (fun s => exp (LSeries (cg χ₁ χ₂ ψ) s)) {s | 1 < s.re} :=
    fun s hs => Fg_eq_exp χ₁ χ₂ ψ hs
  rw [hEq.iteratedDeriv_of_isOpen hU n h2]
  refine exp_comp_alternating hU h2 ?_ (fun m => ?_) n
  · refine (LSeries_differentiableOn _).mono fun s hs => ?_
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) fun y hy => cg_summable χ₁ χ₂ ψ (by simpa using hy)) ?_
    exact_mod_cast hs
  · simpa using LSeries.iteratedDeriv_alternating (cg_nonneg h₁ h₂ hψ) (cg_abscissa χ₁ χ₂ ψ) m

private theorem one_le_Fg_two {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} {ψ : DirichletCharacter ℂ N} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n) : 1 ≤ Fg χ₁ χ₂ ψ 2 := by
  have h0 := LSeries.iteratedDeriv_alternating (cg_nonneg h₁ h₂ hψ) (cg_abscissa χ₁ χ₂ ψ) 0
  simp only [pow_zero, one_mul, iteratedDeriv_zero, ofReal_ofNat] at h0
  rw [Fg_eq_exp χ₁ χ₂ ψ (by norm_num), eq_re_of_ofReal_le h0, ← ofReal_exp]
  exact_mod_cast Real.one_le_exp (by exact_mod_cast (Complex.le_def.mp h0).1)


/-- `L(s,χ₁)L(s,χ₂)L(s,ψ)`. -/
private noncomputable def L3 (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  LFunction χ₁ s * LFunction χ₂ s * LFunction ψ s

private lemma L3_differentiable {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    {ψ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) :
    Differentiable ℂ (L3 χ₁ χ₂ ψ) :=
  ((differentiable_LFunction h1).mul (differentiable_LFunction h2)).mul
    (differentiable_LFunction hψ1)

private lemma Fg_eq (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (s : ℂ) : Fg χ₁ χ₂ ψ s = riemannZeta s * L3 χ₁ χ₂ ψ s := by
  simp only [Fg, L3]; ring

/-- `F(s) - λ/(s-1)`. -/
private noncomputable def G0 (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  Fg χ₁ χ₂ ψ s - L3 χ₁ χ₂ ψ 1 / (s - 1)

/-- The entire function `F(s) - λ/(s-1)`. -/
private noncomputable def Gg (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  Function.update (G0 χ₁ χ₂ ψ) 1 (limUnder (𝓝[≠] 1) (G0 χ₁ χ₂ ψ))

private lemma iteratedDeriv_inv_sub_one (n : ℕ) :
    iteratedDeriv n (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ n * n.factorial := by
  rw [iteratedDeriv_comp_sub_const n (fun s : ℂ => s⁻¹) 1, iteratedDeriv_eq_iterate]
  simp only [iter_deriv_inv]
  norm_num

section
variable {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    {ψ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1)
include h1 h2 hψ1

private lemma G0_tendsto : ∃ l, Tendsto (G0 χ₁ χ₂ ψ) (𝓝[≠] 1) (𝓝 l) := by
  have hL := L3_differentiable h1 h2 hψ1
  refine ⟨Real.eulerMascheroniConstant * L3 χ₁ χ₂ ψ 1 + deriv (L3 χ₁ χ₂ ψ) 1, ?_⟩
  have e1 : Tendsto (fun s => (riemannZeta s - 1 / (s - 1)) * L3 χ₁ χ₂ ψ s) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant * L3 χ₁ χ₂ ψ 1)) :=
    tendsto_riemannZeta_sub_one_div.mul
      (hL.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 : Tendsto (slope (L3 χ₁ χ₂ ψ) 1) (𝓝[≠] 1) (𝓝 (deriv (L3 χ₁ χ₂ ψ) 1)) :=
    hasDerivAt_iff_tendsto_slope.mp (hL 1).hasDerivAt
  refine (e1.add e2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [G0, Fg_eq, slope_def_field]
  field_simp
  ring

private lemma G0_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (G0 χ₁ χ₂ ψ) s := by
  have hL := L3_differentiable h1 h2 hψ1
  have h0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hF : DifferentiableAt ℂ (Fg χ₁ χ₂ ψ) s := by
    rw [show Fg χ₁ χ₂ ψ = fun s => riemannZeta s * L3 χ₁ χ₂ ψ s from funext (Fg_eq χ₁ χ₂ ψ)]
    exact (differentiableAt_riemannZeta hs).mul (hL s)
  have hD : DifferentiableAt ℂ (fun s : ℂ => L3 χ₁ χ₂ ψ 1 / (s - 1)) s :=
    (differentiableAt_const (L3 χ₁ χ₂ ψ 1)).div (differentiableAt_id.sub_const 1) h0
  exact hF.sub hD

private lemma Gg_differentiable : Differentiable ℂ (Gg χ₁ χ₂ ψ) := by
  obtain ⟨l, hl⟩ := G0_tendsto h1 h2 hψ1
  have hd : DifferentiableOn ℂ (G0 χ₁ χ₂ ψ) (Set.univ \ {1}) := fun s hs =>
    (G0_differentiableAt h1 h2 hψ1 hs.2).differentiableWithinAt
  have ho := Filter.IsBoundedUnder.isLittleO_sub_self_inv
    ((hl.sub_const (G0 χ₁ χ₂ ψ 1)).norm.isBoundedUnder_le :
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (1 : ℂ)) (norm ∘ fun z => G0 χ₁ χ₂ ψ z - G0 χ₁ χ₂ ψ 1))
  exact differentiableOn_univ.mp (differentiableOn_update_limUnder_of_isLittleO
    Filter.univ_mem hd ho)

omit h1 h2 hψ1 in
private lemma Gg_of_ne {s : ℂ} (hs : s ≠ 1) :
    Gg χ₁ χ₂ ψ s = Fg χ₁ χ₂ ψ s - L3 χ₁ χ₂ ψ 1 / (s - 1) := by
  simp [Gg, Function.update_of_ne hs, G0]

private lemma Fg_analyticAt_two : AnalyticAt ℂ (Fg χ₁ χ₂ ψ) 2 := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 1 < s.re}) (fun s hs => ?_)
    (hU.mem_nhds (by simp))
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [show Fg χ₁ χ₂ ψ = fun s => riemannZeta s * L3 χ₁ χ₂ ψ s from funext (Fg_eq χ₁ χ₂ ψ)]
  exact ((differentiableAt_riemannZeta hs1).mul
    (L3_differentiable h1 h2 hψ1 s)).differentiableWithinAt

private lemma Gg_iteratedDeriv (n : ℕ) : iteratedDeriv n (Gg χ₁ χ₂ ψ) 2 =
    iteratedDeriv n (Fg χ₁ χ₂ ψ) 2 - L3 χ₁ χ₂ ψ 1 * ((-1) ^ n * n.factorial) := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hEq : Set.EqOn (Gg χ₁ χ₂ ψ)
      (fun s => Fg χ₁ χ₂ ψ s - L3 χ₁ χ₂ ψ 1 * (s - 1)⁻¹) {s | 1 < s.re} := by
    intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    simp only [Gg_of_ne hs1, div_eq_mul_inv]
  have hinv : AnalyticAt ℂ (fun s : ℂ => (s - 1)⁻¹) 2 :=
    ((analyticAt_id).sub analyticAt_const).inv (by norm_num)
  rw [hEq.iteratedDeriv_of_isOpen hU n (by simp), iteratedDeriv_fun_sub
    (g := fun s => L3 χ₁ χ₂ ψ 1 * (s - 1)⁻¹)
    (Fg_analyticAt_two h1 h2 hψ1).contDiffAt (analyticAt_const.mul hinv).contDiffAt,
    iteratedDeriv_const_mul_field (n := n) (x := (2 : ℂ)) (L3 χ₁ χ₂ ψ 1) (fun s : ℂ => (s - 1)⁻¹),
    iteratedDeriv_inv_sub_one]

end

private lemma core_bound {w l B : ℝ} {b r : ℕ → ℝ} (hw1 : 1 < w) (hb : ∀ n, 0 ≤ b n)
    (hb0 : 1 ≤ b 0) (hr : ∀ n, r n = w ^ n * (b n - l)) (hrB : ∀ n, |r n| ≤ B * (3 / 4) ^ n)
    {S : ℝ} (hS : HasSum r S) {M : ℕ} (hM : 1 ≤ M) :
    1 - l * w ^ M / (w - 1) - 4 * B * (3 / 4) ^ M ≤ S - l / (w - 1) := by
  have hw0 : 0 < w - 1 := by linarith
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add M]
  have hsplit : ∑ i ∈ Finset.range M, r i =
      ∑ i ∈ Finset.range M, w ^ i * b i - l * ((w ^ M - 1) / (w - 1)) := by
    rw [← geom_sum_eq hw1.ne', Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hr]; ring
  have hfirst : 1 ≤ ∑ i ∈ Finset.range M, w ^ i * b i := by
    have := Finset.single_le_sum (f := fun i => w ^ i * b i)
      (fun i _ => mul_nonneg (pow_nonneg (by linarith) i) (hb i))
      (Finset.mem_range.mpr (by omega : 0 < M))
    simp only [pow_zero, one_mul] at this
    linarith
  have hgeo : HasSum (fun n : ℕ => -(B * (3 / 4) ^ M * (3 / 4) ^ n))
      (-(B * (3 / 4) ^ M * (1 - 3 / 4)⁻¹)) :=
    ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).neg
  have htail : -(4 * B * (3 / 4) ^ M) ≤ ∑' i, r (i + M) := by
    have h := hasSum_le (fun n => ?_) hgeo
      ((summable_nat_add_iff M).mpr hS.summable).hasSum
    · convert h using 1; norm_num; ring
    · have := (abs_le.mp (hrB (n + M))).1
      rw [pow_add] at this
      linarith
  rw [hsplit]
  have e : l * ((w ^ M - 1) / (w - 1)) = l * w ^ M / (w - 1) - l / (w - 1) := by
    field_simp
  linarith

private lemma choose_M {K Q t : ℝ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ M : ℕ, 1 ≤ M ∧ 4 * (K * Q ^ 2) * (3 / 4) ^ M ≤ 1 / 2 ∧
      (1 + t) ^ M ≤ Real.exp (4 * Real.log (8 * K) + 2) * Q ^ (8 * t) := by
  have hKQ : 0 < 8 * K * Q ^ 2 := by positivity
  set M := ⌈4 * Real.log (8 * K * Q ^ 2)⌉₊ + 1 with hMdef
  have hLnn : 0 ≤ Real.log (8 * K * Q ^ 2) :=
    Real.log_nonneg (by nlinarith [one_le_pow₀ hQ (n := 2)])
  have hM1 : 4 * Real.log (8 * K * Q ^ 2) ≤ M - 1 := by
    rw [hMdef]; push_cast; linarith [Nat.le_ceil (4 * Real.log (8 * K * Q ^ 2))]
  have hM2 : (M : ℝ) ≤ 4 * Real.log (8 * K * Q ^ 2) + 2 := by
    rw [hMdef]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.log (8 * K * Q ^ 2))]
  have hlog : Real.log (8 * K * Q ^ 2) = Real.log (8 * K) + 2 * Real.log Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  refine ⟨M, by omega, ?_, ?_⟩
  · have h34 : (3 / 4 : ℝ) ^ M ≤ Real.exp (-(M / 4)) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have h2 : Real.exp (-(M / 4)) ≤ (8 * K * Q ^ 2)⁻¹ := by
      rw [← Real.exp_log hKQ, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith
    calc 4 * (K * Q ^ 2) * (3 / 4) ^ M ≤ 4 * (K * Q ^ 2) * (8 * K * Q ^ 2)⁻¹ := by
          gcongr; exact h34.trans h2
      _ = 1 / 2 := by field_simp; ring
  · have hQ0 : 0 < Q := by linarith
    calc (1 + t) ^ M ≤ Real.exp t ^ M := by
          gcongr; linarith [Real.add_one_le_exp t]
      _ = Real.exp (t * M) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((4 * Real.log (8 * K) + 2) + 8 * t * Real.log Q) := by
          apply Real.exp_le_exp.mpr
          have h8K : 0 ≤ Real.log (8 * K) := Real.log_nonneg (by linarith)
          have hlQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
          rw [hlog] at hM2
          nlinarith
      _ = Real.exp (4 * Real.log (8 * K) + 2) * Q ^ (8 * t) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hQ0]; ring_nf


private lemma sphere_facts {z : ℂ} (hz : z ∈ sphere (2 : ℂ) (3 / 2)) :
    1 / 2 ≤ z.re ∧ ‖z‖ + 1 ≤ 9 / 2 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ z ≠ 1 := by
  rw [mem_sphere_iff_norm] at hz
  have h1 : |(z - 2).re| ≤ ‖z - 2‖ := abs_re_le_norm _
  have h2 : ‖z‖ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := by
    simpa using norm_add_le (z - 2) 2
  have h3 : ‖z - 2‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by
    simpa [sub_sub, show (1 : ℂ) + 1 = 2 by norm_num] using norm_sub_le (z - 1) 1
  simp only [sub_re, re_ofNat, Complex.norm_ofNat, norm_one] at h1 h2 h3
  refine ⟨by linarith [(abs_le.mp h1).1], by linarith, by linarith, ?_⟩
  rintro rfl
  norm_num at hz

private lemma exists_zeta_bound_sphere :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖riemannZeta z‖ ≤ Z := by
  obtain ⟨Z, hZ⟩ := (isCompact_sphere (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    (f := riemannZeta) fun z hz =>
      (differentiableAt_riemannZeta (sphere_facts hz).2.2.2).continuousAt.continuousWithinAt
  exact ⟨max Z 0, le_max_right _ _, fun z hz => (hZ z hz).trans (le_max_left _ _)⟩

private lemma L3_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re → ‖LFunction χ s‖ ≤ C * q * (‖s‖ + 1))
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} {ψ : DirichletCharacter ℂ N}
    (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) (hN : N ≤ q₁ * q₂) {s : ℂ} {A : ℝ}
    (hs : 1 / 2 ≤ s.re) (hA : ‖s‖ + 1 ≤ A) :
    ‖L3 χ₁ χ₂ ψ s‖ ≤ (C * A) ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ 2 := by
  have hb : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ s‖ ≤ C * q * A := fun q _ χ hχ =>
    (hC q χ hχ s hs).trans (by gcongr)
  have hNr : (N : ℝ) ≤ q₁ * q₂ := by exact_mod_cast hN
  calc ‖L3 χ₁ χ₂ ψ s‖ = ‖LFunction χ₁ s‖ * ‖LFunction χ₂ s‖ * ‖LFunction ψ s‖ := by
        simp only [L3, norm_mul]
    _ ≤ (C * q₁ * A) * (C * q₂ * A) * (C * N * A) := by
        have hA0 : 0 ≤ A := (norm_nonneg s).trans (by linarith)
        exact mul_le_mul (mul_le_mul (hb q₁ χ₁ h1) (hb q₂ χ₂ h2) (norm_nonneg _)
          (by positivity)) (hb N ψ hψ1) (norm_nonneg _) (by positivity)
    _ = (C * A) ^ 3 * (q₁ * q₂ * N) := by ring
    _ ≤ (C * A) ^ 3 * (q₁ * q₂ * (q₁ * q₂)) := by
        have : 0 ≤ C * A := mul_nonneg hC0 ((norm_nonneg s).trans (by linarith))
        gcongr
    _ = (C * A) ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ 2 := by push_cast; ring

/-- Normalized Taylor coefficients of `F` at `2`. -/
private noncomputable def bcoef (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (n : ℕ) : ℝ :=
  ((-1 : ℂ) ^ n * iteratedDeriv n (Fg χ₁ χ₂ ψ) 2).re / n.factorial

/-- Real parts of the Taylor terms of `G` at `2`, evaluated at `σ`. -/
private noncomputable def tcoef (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (ψ : DirichletCharacter ℂ N) (σ : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ n • iteratedDeriv n (Gg χ₁ χ₂ ψ) 2).re

section
variable {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    {ψ : DirichletCharacter ℂ N}

private lemma tcoef_hasSum (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) (σ : ℝ) :
    HasSum (tcoef χ₁ χ₂ ψ σ) (Gg χ₁ χ₂ ψ σ).re :=
  Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_of_entire (Gg_differentiable h1 h2 hψ1) 2 σ)

private lemma tcoef_eq (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) (σ : ℝ) (n : ℕ) :
    tcoef χ₁ χ₂ ψ σ n = (2 - σ) ^ n * (bcoef χ₁ χ₂ ψ n - (L3 χ₁ χ₂ ψ 1).re) := by
  have hn0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have e2 : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
  have hDF : iteratedDeriv n (Fg χ₁ χ₂ ψ) 2 =
      (-1) ^ n * ((-1 : ℂ) ^ n * iteratedDeriv n (Fg χ₁ χ₂ ψ) 2) := by
    rw [← mul_assoc, e2, one_mul]
  have e1 : ((σ : ℂ) - 2) ^ n = (-1) ^ n * (((2 - σ) ^ n : ℝ) : ℂ) := by
    push_cast; rw [← mul_pow]; ring_nf
  generalize hz : (-1 : ℂ) ^ n * iteratedDeriv n (Fg χ₁ χ₂ ψ) 2 = z at hDF
  have hb : bcoef χ₁ χ₂ ψ n = z.re / n.factorial := by rw [bcoef, hz]
  have hf : (n.factorial : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ n • iteratedDeriv n (Gg χ₁ χ₂ ψ) 2 =
      (((2 - σ) ^ n : ℝ) : ℂ) * (z / n.factorial - L3 χ₁ χ₂ ψ 1) := by
    rw [Gg_iteratedDeriv h1 h2 hψ1, hDF, e1, smul_eq_mul, smul_eq_mul]
    calc (n.factorial : ℂ)⁻¹ * ((-1) ^ n * (((2 - σ) ^ n : ℝ) : ℂ) *
          ((-1) ^ n * z - L3 χ₁ χ₂ ψ 1 * ((-1) ^ n * n.factorial)))
        = ((-1) ^ n * (-1) ^ n) * ((((2 - σ) ^ n : ℝ) : ℂ) * (z * (n.factorial : ℂ)⁻¹ -
          L3 χ₁ χ₂ ψ 1 * ((n.factorial : ℂ)⁻¹ * n.factorial))) := by ring
      _ = _ := by rw [e2, inv_mul_cancel₀ hn0]; ring
  rw [tcoef, hf, re_ofReal_mul, sub_re, Complex.div_natCast_re, hb]

private lemma bcoef_nonneg (hr1 : χ₁ ^ 2 = 1) (hr2 : χ₂ ^ 2 = 1) (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n)
    (n : ℕ) : 0 ≤ bcoef χ₁ χ₂ ψ n :=
  div_nonneg (by simpa using (Complex.le_def.mp (Fg_iteratedDeriv_alternating hr1 hr2 hψ n)).1)
    (Nat.cast_nonneg _)

private lemma one_le_bcoef_zero (hr1 : χ₁ ^ 2 = 1) (hr2 : χ₂ ^ 2 = 1)
    (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n) : 1 ≤ bcoef χ₁ χ₂ ψ 0 := by
  simpa [bcoef] using (Complex.le_def.mp (one_le_Fg_two hr1 hr2 hψ)).1

private lemma tcoef_bound (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) {B : ℝ}
    (hG : ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖Gg χ₁ χ₂ ψ z‖ ≤ B) {σ : ℝ} (hσ1 : 7 / 8 ≤ σ)
    (hσ2 : σ < 1) (n : ℕ) : |tcoef χ₁ χ₂ ψ σ n| ≤ B * (3 / 4) ^ n := by
  have hD := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
      (Gg_differentiable h1 h2 hψ1).diffContOnCl hG
  have hB : 0 ≤ B := (norm_nonneg _).trans (hG (7 / 2) (by
    rw [mem_sphere_iff_norm, show (7 / 2 : ℂ) - 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      norm_real]
    norm_num))
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnw : ‖(σ : ℂ) - 2‖ = 2 - σ := by
    rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  calc |tcoef χ₁ χ₂ ψ σ n| ≤ ‖(n.factorial : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ n •
        iteratedDeriv n (Gg χ₁ χ₂ ψ) 2‖ := abs_re_le_norm _
    _ = (n.factorial : ℝ)⁻¹ * (2 - σ) ^ n * ‖iteratedDeriv n (Gg χ₁ χ₂ ψ) 2‖ := by
        rw [norm_smul, norm_smul, norm_pow, hnw, norm_inv, Complex.norm_natCast]; ring
    _ ≤ (n.factorial : ℝ)⁻¹ * (2 - σ) ^ n * (n.factorial * B / (3 / 2) ^ n) :=
        mul_le_mul_of_nonneg_left hD
          (mul_nonneg (inv_nonneg.mpr hn0.le) (pow_nonneg (by linarith) n))
    _ = ((n.factorial : ℝ)⁻¹ * n.factorial) * (B * ((2 - σ) ^ n / (3 / 2) ^ n)) := by ring
    _ = B * ((2 - σ) / (3 / 2)) ^ n := by
        rw [inv_mul_cancel₀ hn0.ne', one_mul, ← div_pow]
    _ ≤ B * (3 / 4) ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ n) hB
        · have : 0 ≤ 2 - σ := by linarith
          positivity
        · rw [div_le_iff₀ (by norm_num)]; linarith

private lemma Fg_re_eq {σ : ℝ} (hσ2 : σ < 1) :
    (Fg χ₁ χ₂ ψ σ).re = (Gg χ₁ χ₂ ψ σ).re - (L3 χ₁ χ₂ ψ 1).re / ((2 - σ) - 1) := by
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ2.ne
  have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [Gg_of_ne hne, sub_re, this, Complex.div_ofReal_re]
  have : (2 - σ) - 1 = -(σ - 1) := by ring
  rw [this, div_neg]; ring

private lemma goldfeld_aux (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1) (hψ1 : ψ ≠ 1) (hr1 : χ₁ ^ 2 = 1)
    (hr2 : χ₂ ^ 2 = 1) (hψ : ∀ n : ℕ, ψ n = χ₁ n * χ₂ n) {B : ℝ}
    (hG : ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖Gg χ₁ χ₂ ψ z‖ ≤ B) {σ : ℝ} (hσ1 : 7 / 8 ≤ σ)
    (hσ2 : σ < 1) {M : ℕ} (hM : 1 ≤ M) :
    1 - (L3 χ₁ χ₂ ψ 1).re * (1 + (1 - σ)) ^ M / (1 - σ) - 4 * B * (3 / 4) ^ M ≤
      (Fg χ₁ χ₂ ψ σ).re := by
  have := core_bound (w := 2 - σ) (by linarith) (bcoef_nonneg hr1 hr2 hψ)
    (one_le_bcoef_zero hr1 hr2 hψ) (tcoef_eq h1 h2 hψ1 σ) (tcoef_bound h1 h2 hψ1 hG hσ1 hσ2)
    (tcoef_hasSum h1 h2 hψ1 σ) hM
  rw [Fg_re_eq hσ2]
  have e : (2 - σ) - 1 = 1 - σ := by ring
  have e' : (2 : ℝ) - σ = 1 + (1 - σ) := by ring
  rw [e, e'] at this
  rw [e]
  exact this

end

private theorem goldfeld : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (q₁ q₂ N : ℕ) [NeZero q₁] [NeZero q₂] [NeZero N] (χ₁ : DirichletCharacter ℂ q₁)
      (χ₂ : DirichletCharacter ℂ q₂) (ψ : DirichletCharacter ℂ N),
      χ₁ ≠ 1 → χ₂ ≠ 1 → ψ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → (∀ n : ℕ, ψ n = χ₁ n * χ₂ n) →
      N ≤ q₁ * q₂ → ∀ σ : ℝ, 7 / 8 ≤ σ → σ < 1 →
      1 / 2 - C₁ * ‖L3 χ₁ χ₂ ψ 1‖ * ((q₁ * q₂ : ℕ) : ℝ) ^ (8 * (1 - σ)) / (1 - σ) ≤
        (Fg χ₁ χ₂ ψ σ).re := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_LFunction_le_of_half_le_re
  obtain ⟨Z, hZ0, hZ⟩ := exists_zeta_bound_sphere
  obtain ⟨K, hK1, hKdef⟩ : ∃ K : ℝ, 1 ≤ K ∧ K = 1 + Z * (C * (9 / 2)) ^ 3 + 2 * (C * 2) ^ 3 := by
    refine ⟨_, ?_, rfl⟩
    have : 0 ≤ Z * (C * (9 / 2)) ^ 3 := by positivity
    have : 0 ≤ 2 * (C * 2) ^ 3 := by positivity
    linarith
  refine ⟨Real.exp (4 * Real.log (8 * K) + 2), Real.exp_pos _, ?_⟩
  intro q₁ q₂ N _ _ _ χ₁ χ₂ ψ h1 h2 hψ1 hr1 hr2 hψ hN σ hσ1 hσ2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((q₁ * q₂ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hQ]
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have hL1 := L3_bound (s := 1) (A := 2) hC0.le hC h1 h2 hψ1 hN (by norm_num) (by norm_num)
  rw [← hQ] at hL1
  have hG : ∀ z ∈ sphere (2 : ℂ) (3 / 2), ‖Gg χ₁ χ₂ ψ z‖ ≤ K * Q ^ 2 := by
    intro z hz
    obtain ⟨hre, hnorm, hsub, hne⟩ := sphere_facts hz
    have hLz := L3_bound hC0.le hC h1 h2 hψ1 hN hre hnorm
    rw [← hQ] at hLz
    rw [Gg_of_ne hne, Fg_eq]
    calc ‖riemannZeta z * L3 χ₁ χ₂ ψ z - L3 χ₁ χ₂ ψ 1 / (z - 1)‖
        ≤ ‖riemannZeta z‖ * ‖L3 χ₁ χ₂ ψ z‖ + ‖L3 χ₁ χ₂ ψ 1‖ / ‖z - 1‖ := by
          rw [← norm_mul, ← norm_div]; exact norm_sub_le _ _
      _ ≤ Z * ((C * (9 / 2)) ^ 3 * Q ^ 2) + ((C * 2) ^ 3 * Q ^ 2) / (1 / 2) := by
          gcongr
          exact hZ z hz
      _ = (Z * (C * (9 / 2)) ^ 3 + 2 * (C * 2) ^ 3) * Q ^ 2 := by ring
      _ ≤ K * Q ^ 2 := by gcongr; linarith
  have ht0 : 0 < 1 - σ := by linarith
  obtain ⟨M, hM1, hMa, hMb⟩ := choose_M hK1 hQ1 ht0 (by linarith)
  have hmain := goldfeld_aux h1 h2 hψ1 hr1 hr2 hψ hG hσ1 hσ2 hM1
  have hlw : (L3 χ₁ χ₂ ψ 1).re * (1 + (1 - σ)) ^ M / (1 - σ) ≤
      Real.exp (4 * Real.log (8 * K) + 2) * ‖L3 χ₁ χ₂ ψ 1‖ * Q ^ (8 * (1 - σ)) / (1 - σ) := by
    apply div_le_div_of_nonneg_right _ ht0.le
    calc (L3 χ₁ χ₂ ψ 1).re * (1 + (1 - σ)) ^ M ≤ ‖L3 χ₁ χ₂ ψ 1‖ * (1 + (1 - σ)) ^ M :=
          mul_le_mul_of_nonneg_right (re_le_norm _) (by positivity)
      _ ≤ ‖L3 χ₁ χ₂ ψ 1‖ * (Real.exp (4 * Real.log (8 * K) + 2) * Q ^ (8 * (1 - σ))) :=
          mul_le_mul_of_nonneg_left hMb (norm_nonneg _)
      _ = _ := by ring
  linarith


/-- The product of `χ₁` and `χ₂` at level `q₁ q₂`. -/
private noncomputable def prodChar {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : DirichletCharacter ℂ (q₁ * q₂) :=
  changeLevel (dvd_mul_right q₁ q₂) χ₁ * changeLevel (dvd_mul_left q₂ q₁) χ₂

private lemma changeLevel_apply_nat {q m : ℕ} (χ : DirichletCharacter ℂ q) (h : q ∣ m) (n : ℕ)
    (hn : n.Coprime m) : changeLevel h χ n = χ n := by
  have := changeLevel_eq_cast_of_dvd' χ h (a := (n : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hn)
  simpa using this

private lemma prodChar_apply {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂)
    (n : ℕ) : prodChar χ₁ χ₂ n = χ₁ n * χ₂ n := by
  rw [prodChar, MulChar.mul_apply]
  by_cases hn : n.Coprime (q₁ * q₂)
  · rw [changeLevel_apply_nat _ _ _ hn, changeLevel_apply_nat _ _ _ hn]
  · have hu : ¬ IsUnit (n : ZMod (q₁ * q₂)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu, zero_mul]
    rw [Nat.coprime_mul_iff_right, not_and_or] at hn
    rcases hn with h | h
    · rw [MulChar.map_nonunit χ₁ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit χ₂ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

private lemma prodChar_sq {q₁ q₂ : ℕ} {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) : prodChar χ₁ χ₂ ^ 2 = 1 := by
  rw [prodChar, mul_pow, ← map_pow, ← map_pow, h₁, h₂, map_one, map_one, one_mul]

private lemma changeLevel_eq_of_prodChar_eq_one {q₁ q₂ : ℕ} {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₂ : χ₂ ^ 2 = 1) (h : prodChar χ₁ χ₂ = 1) :
    changeLevel (dvd_mul_right q₁ q₂) χ₁ = changeLevel (dvd_mul_left q₂ q₁) χ₂ := by
  have h2' : changeLevel (dvd_mul_left q₂ q₁) χ₂ ^ 2 = 1 := by rw [← map_pow, h₂, map_one]
  calc changeLevel (dvd_mul_right q₁ q₂) χ₁
      = prodChar χ₁ χ₂ * changeLevel (dvd_mul_left q₂ q₁) χ₂ := by
        rw [prodChar, mul_assoc, ← sq, h2', mul_one]
    _ = _ := by rw [h, one_mul]

private lemma natCast_eight_mul_sub_one {M q : ℕ} (hq : 1 ≤ q) (hM : M ∣ 8 * q) :
    (((8 * q - 1 : ℕ)) : ZMod M) = -1 := by
  rw [Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff _ _).mpr hM]; simp

/-- The non-trivial character modulo `4`. -/
private noncomputable def X4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
/-- A non-trivial real character modulo `8`. -/
private noncomputable def X8 : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

private lemma X4_sq : X4 ^ 2 = 1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mp (ZMod.isQuadratic_χ₄.comp _)
private lemma X8_sq : X8 ^ 2 = 1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mp (ZMod.isQuadratic_χ₈.comp _)

private lemma X4_neg_one : X4 (-1) = -1 := by
  have : ZMod.χ₄ (-1) = -1 := by decide
  simp [X4, MulChar.ringHomComp_apply, this]
private lemma X8_neg_one : X8 (-1) = 1 := by
  have : ZMod.χ₈ (-1) = 1 := by decide
  simp [X8, MulChar.ringHomComp_apply, this]

private lemma X4_ne_one : X4 ≠ 1 := by
  intro h
  have := X4_neg_one
  rw [h, MulChar.one_apply isUnit_one.neg] at this
  norm_num at this

private lemma X8_ne_one : X8 ≠ 1 := by
  intro h
  have h3 : X8 3 = -1 := by
    simp [X8, MulChar.ringHomComp_apply]
  rw [h, MulChar.one_apply ⟨⟨3, 3, by decide, by decide⟩, rfl⟩] at h3
  norm_num at h3

private lemma prodChar_X4_or_X8 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    prodChar X4 χ ≠ 1 ∨ prodChar X8 χ ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h8⟩ := hcon
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set n := 8 * q - 1
  have d4 : 4 ∣ 8 * q := Dvd.dvd.mul_right (by norm_num) q
  have d8 : 8 ∣ 8 * q := Dvd.intro q rfl
  have e4 : prodChar X4 χ n = 1 := by
    rw [h4]
    exact MulChar.one_apply (by
      rw [natCast_eight_mul_sub_one hq (mul_dvd_mul_right (by norm_num : 4 ∣ 8) q)]
      exact isUnit_one.neg)
  have e8 : prodChar X8 χ n = 1 := by
    rw [h8]
    exact MulChar.one_apply (by rw [natCast_eight_mul_sub_one hq dvd_rfl]; exact isUnit_one.neg)
  rw [prodChar_apply, natCast_eight_mul_sub_one hq d4, X4_neg_one] at e4
  rw [prodChar_apply, natCast_eight_mul_sub_one hq d8, X8_neg_one] at e8
  rw [one_mul] at e8
  rw [e8] at e4
  norm_num at e4

private lemma LFunction_eq_zero_of_prodChar_eq_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (hr2 : χ₂ ^ 2 = 1) (h : prodChar χ₁ χ₂ = 1) {β : ℝ} (hβ : 0 < β)
    (hz : LFunction χ₁ β = 0) : LFunction χ₂ β = 0 := by
  have e := congrArg (fun χ => LFunction χ (β : ℂ)) (changeLevel_eq_of_prodChar_eq_one hr2 h)
  rw [LFunction_changeLevel _ _ (Or.inl h1), LFunction_changeLevel _ _ (Or.inl h2), hz,
    zero_mul] at e
  have hprod : ∏ p ∈ (q₁ * q₂).primeFactors, (1 - χ₂ p * (p : ℂ) ^ (-(β : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hlt : ‖χ₂ p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
      rw [norm_mul, norm_natCast_cpow_of_pos (by omega)]
      simp only [neg_re, ofReal_re]
      calc ‖χ₂ p‖ * (p : ℝ) ^ (-β) ≤ 1 * (p : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right (χ₂.norm_le_one _) (by positivity)
        _ < 1 := by
          rw [one_mul]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1) (by linarith)
    intro h0
    have : χ₂ p * (p : ℂ) ^ (-(β : ℂ)) = 1 := by linear_combination -h0
    rw [this, norm_one] at hlt
    exact lt_irrefl _ hlt
  exact (mul_eq_zero.mp e.symm).resolve_right hprod

private lemma LFunction_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h1 : χ ≠ 1)
    (h2 : χ ^ 2 = 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hnz : ∀ σ : ℝ, β ≤ σ → σ < 1 → LFunction χ σ ≠ 0) : 0 < (LFunction χ β).re := by
  set f : ℝ → ℝ := fun σ => (LFunction χ σ).re with hfdef
  have hf : Continuous f :=
    continuous_re.comp ((differentiable_LFunction h1).continuous.comp continuous_ofReal)
  have hreal : ∀ σ : ℝ, 0 < σ → LFunction χ σ = (f σ : ℂ) := fun σ hσ =>
    Complex.ext (by simp [f]) (by simp [LFunction_ofReal_im_eq_zero χ h2 h1 hσ])
  have hf1ne : f 1 ≠ 0 := by
    intro h0
    apply LFunction_apply_one_ne_zero h1
    have := hreal 1 one_pos
    rw [h0] at this
    simpa using this
  have hf1 : 0 ≤ f 1 := by
    refine ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto f (𝓝[>] 1) (𝓝 (f 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (LFunction_ofReal_re_pos χ h2 hσ).le
  have hf1p : 0 < f 1 := lt_of_le_of_ne hf1 (Ne.symm hf1ne)
  by_contra hneg
  push Not at hneg
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc hβ1.le hf.continuousOn ⟨hneg, hf1p.le⟩
  rcases eq_or_lt_of_le hσ.2 with h | h
  · rw [h] at hσ0; exact hf1ne hσ0
  · refine hnz σ hσ.1 h ?_
    rw [hreal σ (by linarith [hσ.1]), hσ0]
    simp

private lemma log_le_aux {ε : ℝ} (hε : 0 < ε) (qa q : ℕ) (hq : 1 ≤ q) :
    Real.log (((qa * q : ℕ) : ℝ) + 2) ≤ (Real.log (qa + 2) + 2 / ε) * (q : ℝ) ^ (ε / 2) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (1 : ℝ) ≤ (q : ℝ) ^ (ε / 2) := Real.one_le_rpow hq1 (by positivity)
  have h1 : ((qa * q : ℕ) : ℝ) + 2 ≤ (qa + 2) * q := by push_cast; nlinarith
  have hl0 : 0 ≤ Real.log (qa + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg qa : (0:ℝ) ≤ qa)])
  calc Real.log (((qa * q : ℕ) : ℝ) + 2) ≤ Real.log ((qa + 2) * q) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log (qa + 2) + Real.log q := Real.log_mul (by positivity) (by positivity)
    _ ≤ Real.log (qa + 2) * (q : ℝ) ^ (ε / 2) + (q : ℝ) ^ (ε / 2) / (ε / 2) := by
        gcongr
        · exact le_mul_of_one_le_right hl0 hqp
        · exact Real.log_le_rpow_div (by positivity) (by positivity)
    _ = (Real.log (qa + 2) + 2 / ε) * (q : ℝ) ^ (ε / 2) := by field_simp

private lemma lower_of_goldfeld {ε δ : ℝ} (hε : 0 < ε) (hδ8 : δ ≤ 1 / 8) (hδε : 16 * δ ≤ ε)
    {qa : ℕ} [NeZero qa] {χa : DirichletCharacter ℂ qa} (ha1 : χa ≠ 1) (ha2 : χa ^ 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (htδ : t ≤ δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      prodChar χa χ ≠ 1 → (Fg χa χ (prodChar χa χ) ((1 - t : ℝ) : ℂ)).re ≤ 0 →
      c * (q : ℝ) ^ (-ε) ≤ ‖LFunction χ 1‖ := by
  obtain ⟨C₁, hC₁, hG⟩ := goldfeld
  obtain ⟨Cu, hCu, hU⟩ := exists_norm_LFunction_one_le
  have hA : 0 < ‖LFunction χa 1‖ := norm_pos_iff.mpr (LFunction_apply_one_ne_zero ha1)
  have hl : 0 < Real.log (qa + 2) + 2 / ε := by
    have : 0 ≤ Real.log (qa + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg qa : (0:ℝ) ≤ qa)])
    positivity
  set D := 2 * C₁ * ‖LFunction χa 1‖ * Cu * (qa : ℝ) ^ (ε / 2) * (Real.log (qa + 2) + 2 / ε)
    with hDdef
  have hqa : 0 < (qa : ℝ) ^ (ε / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne qa)) _
  have hD : 0 < D := by positivity
  refine ⟨t / D, div_pos ht0 hD, ?_⟩
  intro q _ χ hχ1 hχ2 hψ1 hF
  have hg := hG qa q (qa * q) χa χ (prodChar χa χ) ha1 hχ1 hψ1 ha2 hχ2 (prodChar_apply χa χ)
    le_rfl (1 - t) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hg
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set Q : ℝ := ((qa * q : ℕ) : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  have key1 : t ≤ 2 * C₁ * ‖L3 χa χ (prodChar χa χ) 1‖ * Q ^ (8 * t) := by
    have h' : 1 / 2 ≤ C₁ * ‖L3 χa χ (prodChar χa χ) 1‖ * Q ^ (8 * t) / t := by linarith
    rw [le_div_iff₀ ht0] at h'
    linarith
  have hL3 : ‖L3 χa χ (prodChar χa χ) 1‖ ≤
      ‖LFunction χa 1‖ * ‖LFunction χ 1‖ * (Cu * Real.log (Q + 2)) := by
    rw [L3, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hU _ _ hψ1) (by positivity)
  have hQpow : Q ^ (8 * t) ≤ (qa : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    calc Q ^ (8 * t) ≤ Q ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      _ = _ := by rw [hQ]; push_cast; rfl
  have hlog := log_le_aux hε qa q hq
  rw [← hQ] at hlog
  have s1 : t ≤ 2 * C₁ * (‖LFunction χa 1‖ * ‖LFunction χ 1‖ * (Cu * ((Real.log (qa + 2) +
      2 / ε) * (q : ℝ) ^ (ε / 2)))) * ((qa : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) := by
    refine key1.trans ?_
    gcongr
    exact hL3.trans (by gcongr)
  have s2 : (q : ℝ) ^ ε = (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hq)]; ring_nf
  have s3 : t ≤ ‖LFunction χ 1‖ * (D * (q : ℝ) ^ ε) := by
    rw [s2, hDdef]; linarith
  rw [Real.rpow_neg (Nat.cast_nonneg q), ← div_eq_mul_inv, div_div,
    div_le_iff₀ (by positivity)]
  exact s3

private lemma Fg_re_nonpos {qa q N : ℕ} [NeZero qa] [NeZero q] [NeZero N]
    {χa : DirichletCharacter ℂ qa} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ N}
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < (LFunction χa β).re) (ha' : (LFunction χa β).im = 0)
    (hb : 0 < (LFunction χ β).re) (hb' : (LFunction χ β).im = 0)
    (hc : 0 < (LFunction ψ β).re) (hc' : (LFunction ψ β).im = 0) :
    (Fg χa χ ψ β).re ≤ 0 := by
  have e : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz])
  have : Fg χa χ ψ β = riemannZeta β *
      (((LFunction χa β).re * (LFunction χ β).re * (LFunction ψ β).re : ℝ) : ℂ) := by
    rw [Fg, e _ ha', e _ hb', e _ hc']; simp only [ofReal_re]; push_cast; ring
  rw [this, re_mul_ofReal]
  exact mul_nonpos_of_nonpos_of_nonneg (riemannZeta_ofReal_re_neg hβ0 hβ1).le (by positivity)

private lemma Fg_eq_zero_of_left {qa q N : ℕ} [NeZero qa] [NeZero q] [NeZero N]
    {χa : DirichletCharacter ℂ qa} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ N}
    {s : ℂ} (h : LFunction χa s = 0 ∨ LFunction χ s = 0) : (Fg χa χ ψ s).re ≤ 0 := by
  rcases h with h | h <;> simp [Fg, h]

/-- **Siegel's theorem.** For every $\varepsilon > 0$ there is $c > 0$ such that
$|L(1, \chi)| \ge c q^{-\varepsilon}$ for every non-principal Dirichlet character $\chi$ modulo
$q \ge 1$ with $\chi^2 = 1$.

Sources: [C. L. Siegel, *Über die Classenzahl quadratischer Zahlkörper*][siegel1935classenzahl];
[D. M. Goldfeld, *A simple proof of Siegel's theorem*][goldfeld1974siegel];
[H. Davenport, *Multiplicative Number Theory* (Chapter 21)][davenport1980multiplicative]. The proof
here follows Goldfeld's method; the formulation here, for every non-principal character with
$\chi^2 = 1$, and the details of the proof are derived here. The proof distinguishes cases by
whether an exceptional real zero exists, so it gives no computable $c$. -/
theorem siegel {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      c * (q : ℝ) ^ (-ε) ≤ ‖LFunction χ 1‖ := by
  obtain ⟨δ, hδ0, hδ8, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 16 * δ ≤ ε :=
    ⟨min (1 / 8) (ε / 16), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 8 : ℝ) (ε / 16)]⟩
  have hmin : ∀ {a b c d : ℝ}, d ≤ a → a * c ≤ b → 0 ≤ c → d * c ≤ b := fun hda h hc =>
    (mul_le_mul_of_nonneg_right hda hc).trans h
  by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - δ ≤ β ∧ β < 1 ∧ LFunction χ₁ β = 0
  · obtain ⟨q₁, _, χ₁, β, h1, h2, hβ1, hβ2, hz⟩ := hex
    have ht0 : 0 < 1 - β := by linarith
    have htδ : 1 - β ≤ δ := by linarith
    have hβ : ((1 - (1 - β) : ℝ) : ℂ) = β := by push_cast; ring
    obtain ⟨c₁, hc₁, H₁⟩ := lower_of_goldfeld hε hδ8 hδε h1 h2 ht0 htδ
    obtain ⟨c₄, hc₄, H₄⟩ := lower_of_goldfeld hε hδ8 hδε X4_ne_one X4_sq ht0 htδ
    obtain ⟨c₈, hc₈, H₈⟩ := lower_of_goldfeld hε hδ8 hδε X8_ne_one X8_sq ht0 htδ
    refine ⟨min c₁ (min c₄ c₈), lt_min hc₁ (lt_min hc₄ hc₈), ?_⟩
    intro q _ χ hχ1 hχ2
    have hqε : 0 ≤ (q : ℝ) ^ (-ε) := by positivity
    by_cases hp : prodChar χ₁ χ = 1
    · have hzχ : LFunction χ β = 0 :=
        LFunction_eq_zero_of_prodChar_eq_one h1 hχ1 hχ2 hp (by linarith) hz
      rcases prodChar_X4_or_X8 χ with h4 | h8
      · refine hmin ((min_le_right _ _).trans (min_le_left _ _)) ?_ hqε
        exact H₄ q χ hχ1 hχ2 h4 (by rw [hβ]; exact Fg_eq_zero_of_left (Or.inr hzχ))
      · refine hmin ((min_le_right _ _).trans (min_le_right _ _)) ?_ hqε
        exact H₈ q χ hχ1 hχ2 h8 (by rw [hβ]; exact Fg_eq_zero_of_left (Or.inr hzχ))
    · refine hmin (min_le_left _ _) ?_ hqε
      exact H₁ q χ hχ1 hχ2 hp (by rw [hβ]; exact Fg_eq_zero_of_left (Or.inl hz))
  · push Not at hex
    have hβ0 : 0 < 1 - δ := by linarith
    have hpos : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
        0 < (LFunction χ ((1 - δ : ℝ) : ℂ)).re ∧ (LFunction χ ((1 - δ : ℝ) : ℂ)).im = 0 :=
      fun q _ χ h1 h2 => ⟨LFunction_re_pos h1 h2 hβ0 (by linarith)
        (fun σ hσ1 hσ2 => hex q inferInstance χ σ h1 h2 hσ1 hσ2),
        LFunction_ofReal_im_eq_zero χ h2 h1 hβ0⟩
    obtain ⟨c₄, hc₄, H₄⟩ := lower_of_goldfeld hε hδ8 hδε X4_ne_one X4_sq hδ0 le_rfl
    obtain ⟨c₈, hc₈, H₈⟩ := lower_of_goldfeld hε hδ8 hδε X8_ne_one X8_sq hδ0 le_rfl
    refine ⟨min c₄ c₈, lt_min hc₄ hc₈, ?_⟩
    intro q _ χ hχ1 hχ2
    have hqε : 0 ≤ (q : ℝ) ^ (-ε) := by positivity
    obtain ⟨hb, hb'⟩ := hpos q χ hχ1 hχ2
    rcases prodChar_X4_or_X8 χ with h4 | h8
    · obtain ⟨ha, ha'⟩ := hpos 4 X4 X4_ne_one X4_sq
      obtain ⟨hc, hc'⟩ := hpos _ (prodChar X4 χ) h4 (prodChar_sq X4_sq hχ2)
      exact hmin (min_le_left _ _)
        (H₄ q χ hχ1 hχ2 h4 (Fg_re_nonpos hβ0 (by linarith) ha ha' hb hb' hc hc')) hqε
    · obtain ⟨ha, ha'⟩ := hpos 8 X8 X8_ne_one X8_sq
      obtain ⟨hc, hc'⟩ := hpos _ (prodChar X8 χ) h8 (prodChar_sq X8_sq hχ2)
      exact hmin (min_le_right _ _)
        (H₈ q χ hχ1 hχ2 h8 (Fg_re_nonpos hβ0 (by linarith) ha ha' hb hb' hc hc')) hqε


end MathlibExt.NumberTheory.SiegelWalfisz
