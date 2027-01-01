/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Small values of `±1` polynomials on the unit circle (Erdős Problem 525)

Erdős Problem 525: do all but `o(2 ^ n)` of the degree-`n` polynomials with coefficients `±1`
satisfy `|f(z)| < 1` for some `|z| = 1`? What is the behaviour of `min_{|z| = 1} |f(z)|`? The main
result, `almostAllSignPolynomialsSmallOnCircle_holds`, answers the first question positively.

Source: T. F. Bloom, Erdős Problems, Problem #525, https://www.erdosproblems.com/525 (status
PROVED). UnsolvedMath record UM-30006917 (`EP-525`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Only the first question is stated; the second asks for a description. A polynomial is its
coefficient vector in `{±1} ^ (n + 1)`; `o(2 ^ n)` is the exceptional count divided by `2 ^ n`
tending to `0`. Compared with the formal-conjectures statement `ErdosProblems/525.lean` (equivalent
to `erdos_525.parts.i`; no code imported).
-/

@[expose] public section

namespace MathlibExt.Analysis.LittlewoodPolynomialSmallValueErdosProblem525Wanted

/-- The polynomial `∑_{j ≤ n} εⱼ z ^ j` with coefficients `εⱼ = ±1` (`true ↦ 1`, `false ↦ -1`),
evaluated at `z`. -/
def signPolynomialEval {n : ℕ} (ε : Fin (n + 1) → Bool) (z : ℂ) : ℂ :=
  ∑ j, (if ε j then (1 : ℂ) else -1) * z ^ (j : ℕ)

/-- Erdős Problem 525, first question: all but `o(2 ^ n)` of the degree-`n` polynomials with
coefficients `±1` satisfy `|f(z)| < 1` for some `|z| = 1`. -/
def almostAllSignPolynomialsSmallOnCircle : Prop :=
  Filter.Tendsto (fun n : ℕ =>
      ({ε : Fin (n + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖}.ncard : ℝ) /
        2 ^ n)
    Filter.atTop (nhds 0)

open Complex Finset MeasureTheory Filter Topology
open scoped Real

/-! ### Products of cosines -/

/-- The sign `±1` encoded by a `Bool` (`true ↦ 1`, `false ↦ -1`). -/
private noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The sum of `exp (i ∑ⱼ ± xⱼ)` over all sign vectors is `2 ^ m ∏ⱼ cos xⱼ`. -/
private theorem sum_exp_sign {m : ℕ} (x : Fin m → ℝ) :
    ∑ ε : Fin m → Bool, cexp (((∑ j, sgn (ε j) * x j : ℝ) : ℂ) * I) =
      ((2 ^ m * ∏ j, Real.cos (x j) : ℝ) : ℂ) := by
  have h1 (ε : Fin m → Bool) : cexp (((∑ j, sgn (ε j) * x j : ℝ) : ℂ) * I) =
      ∏ j, cexp (((sgn (ε j) * x j : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sum, ofReal_sum, sum_mul]
  have h2 (j : Fin m) : ∑ b : Bool, cexp (((sgn b * x j : ℝ) : ℂ) * I) =
      ((2 * Real.cos (x j) : ℝ) : ℂ) := by
    simp [sgn, Complex.exp_mul_I]
    ring
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
    (fun j b => cexp (((sgn b * x j : ℝ) : ℂ) * I))]
  simp_rw [h2]
  rw [← ofReal_prod, prod_mul_distrib]
  simp

/-- If `|y - x| ≤ π / 2`, then `|cos x| |cos y| ≤ exp (-(y - x) ^ 2 / π ^ 2)`. -/
private theorem abs_cos_mul_cos_le {x y : ℝ} (h : |y - x| ≤ π / 2) :
    |Real.cos x| * |Real.cos y| ≤ Real.exp (-((y - x) ^ 2 / π ^ 2)) := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.cos (y - x) := Real.cos_nonneg_of_mem_Icc (by
    rw [abs_le] at h; exact ⟨by linarith [h.1], h.2⟩)
  have h1 : Real.cos (y - x) ≤ 1 - 2 / π ^ 2 * (y - x) ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by linarith)
  have h2 : Real.cos x * Real.cos y = (Real.cos (y + x) + Real.cos (y - x)) / 2 := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have h3 : 1 - (y - x) ^ 2 / π ^ 2 ≤ Real.exp (-((y - x) ^ 2 / π ^ 2)) := by
    linarith [Real.add_one_le_exp (-((y - x) ^ 2 / π ^ 2))]
  have h4 : 2 / π ^ 2 * (y - x) ^ 2 = 2 * ((y - x) ^ 2 / π ^ 2) := by ring
  rw [← abs_mul, h2, abs_div, abs_two]
  have h5 : |Real.cos (y + x) + Real.cos (y - x)| ≤ 1 + Real.cos (y - x) := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (y + x), Real.cos_le_one (y + x)]
  linarith

/-- If the steps `x (j + 1) - x j` have absolute value at most `π / 2`, then the product of the
`|cos (x j)|` is at most `exp (-(∑ⱼ (x (j + 1) - x j) ^ 2) / (2 π ^ 2))`. -/
private theorem prod_abs_cos_le (x : ℕ → ℝ) (M : ℕ)
    (h : ∀ j < M, |x (j + 1) - x j| ≤ π / 2) :
    ∏ j ∈ range (M + 1), |Real.cos (x j)| ≤
      Real.exp (-(∑ j ∈ range M, (x (j + 1) - x j) ^ 2) / (2 * π ^ 2)) := by
  have key : ∀ N ≤ M, (∏ j ∈ range (N + 1), |Real.cos (x j)|) ^ 2 ≤
      |Real.cos (x N)| * Real.exp (-((∑ j ∈ range N, (x (j + 1) - x j) ^ 2) / π ^ 2)) := by
    intro N
    induction N with
    | zero =>
      intro _
      have h0 := abs_nonneg (Real.cos (x 0))
      have h1 := Real.abs_cos_le_one (x 0)
      simp only [zero_add, prod_range_one, range_zero, sum_empty, zero_div, neg_zero, Real.exp_zero,
        mul_one]
      nlinarith
    | succ N ih =>
      intro hN
      have ih' := ih (by omega)
      have hs := abs_cos_mul_cos_le (h N (by omega))
      rw [prod_range_succ, mul_pow, sum_range_succ, add_div, neg_add, Real.exp_add]
      set P := (∏ j ∈ range (N + 1), |Real.cos (x j)|) ^ 2
      set E := Real.exp (-((∑ j ∈ range N, (x (j + 1) - x j) ^ 2) / π ^ 2))
      set F := Real.exp (-((x (N + 1) - x N) ^ 2 / π ^ 2))
      set a := |Real.cos (x N)|
      set b := |Real.cos (x (N + 1))|
      have hb : 0 ≤ b := abs_nonneg _
      have hE : 0 ≤ E := (Real.exp_pos _).le
      calc P * b ^ 2 ≤ a * E * b ^ 2 := by gcongr
        _ = b * (E * (a * b)) := by ring
        _ ≤ b * (E * F) := by gcongr
  have h1 := key M le_rfl
  have h2 : |Real.cos (x M)| * Real.exp (-((∑ j ∈ range M, (x (j + 1) - x j) ^ 2) / π ^ 2)) ≤
      Real.exp (-(∑ j ∈ range M, (x (j + 1) - x j) ^ 2) / (2 * π ^ 2)) ^ 2 := by
    have h3 : Real.exp (-(∑ j ∈ range M, (x (j + 1) - x j) ^ 2) / (2 * π ^ 2)) ^ 2 =
        Real.exp (-((∑ j ∈ range M, (x (j + 1) - x j) ^ 2) / π ^ 2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have := Real.pi_pos.ne'
      field_simp
      push_cast
      ring
    rw [h3]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact le_of_sq_le_sq (h1.trans h2) (Real.exp_pos _).le

/-! ### Exponential sums along an angle -/

/-- The real part of `z e^{ijθ}`. -/
private noncomputable def phase (z : ℂ) (θ : ℝ) (j : ℕ) : ℝ :=
  (z * cexp (((j * θ : ℝ) : ℂ) * I)).re

/-- The exponential sum `∑_{j < M} e^{ijα}`. -/
private noncomputable def expSum (M : ℕ) (α : ℝ) : ℂ := ∑ j ∈ range M, cexp (((j * α : ℝ) : ℂ) * I)

private theorem phase_eq (z : ℂ) (θ : ℝ) (j : ℕ) :
    phase z θ j = z.re * Real.cos (j * θ) - z.im * Real.sin (j * θ) := by
  rw [phase, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem abs_phase_le (z : ℂ) (θ : ℝ) (j : ℕ) : |phase z θ j| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem phase_succ_sub (z : ℂ) (θ : ℝ) (j : ℕ) :
    phase z θ (j + 1) - phase z θ j = phase (z * (cexp ((θ : ℂ) * I) - 1)) θ j := by
  unfold phase
  rw [← Complex.sub_re]
  congr 1
  have : (((((j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I) = ((j * θ : ℝ) : ℂ) * I + (θ : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_add]
  ring

/-- The sum of the squares of `phase z θ j + phase z' θ' j` over `j < M`, by exponential sums. -/
private theorem sum_phase_sq (z z' : ℂ) (θ θ' : ℝ) (M : ℕ) :
    ∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2 =
      M / 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2) + (z * starRingEnd ℂ z' * expSum M (θ - θ')).re +
      (z ^ 2 * expSum M (2 * θ) + 2 * z * z' * expSum M (θ + θ') +
        z' ^ 2 * expSum M (2 * θ')).re / 2 := by
  have key (j : ℕ) : (phase z θ j + phase z' θ' j) ^ 2 =
      (‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2 +
      (z * starRingEnd ℂ z' * cexp (((j * (θ - θ') : ℝ) : ℂ) * I)).re +
      (z ^ 2 * cexp (((j * (2 * θ) : ℝ) : ℂ) * I) + 2 * z * z' * cexp (((j * (θ + θ') : ℝ) : ℂ) * I)
        + z' ^ 2 * cexp (((j * (2 * θ') : ℝ) : ℂ) * I)).re / 2 := by
    have h1 : ((j * (θ - θ') : ℝ)) = j * θ - j * θ' := by ring
    have h2 : ((j * (2 * θ) : ℝ)) = 2 * (j * θ) := by ring
    have h3 : ((j * (θ + θ') : ℝ)) = j * θ + j * θ' := by ring
    have h4 : ((j * (2 * θ') : ℝ)) = 2 * (j * θ') := by ring
    rw [phase_eq, phase_eq, h1, h2, h3, h4]
    have e1 := Real.sin_sq_add_cos_sq (j * θ)
    have e2 := Real.sin_sq_add_cos_sq (j * θ')
    simp only [pow_two z, pow_two z', Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add,
      Real.cos_two_mul', Real.sin_two_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    generalize Real.cos (j * θ) = c at *
    generalize Real.sin (j * θ) = s at *
    generalize Real.cos (j * θ') = c' at *
    generalize Real.sin (j * θ') = s' at *
    linear_combination ((z.re ^ 2 + z.im ^ 2) / 2) * e1 + ((z'.re ^ 2 + z'.im ^ 2) / 2) * e2
  simp only [key, sum_add_distrib, expSum, mul_sum, Complex.re_sum, ← sum_div, Complex.add_re]
  simp
  ring

private theorem norm_expSum_le_card (M : ℕ) (α : ℝ) : ‖expSum M α‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_range, nsmul_eq_mul, mul_one, le_refl]

private theorem expSum_add (a b : ℕ) (α : ℝ) :
    expSum (a + b) α = expSum a α + cexp (((a * α : ℝ) : ℂ) * I) * expSum b α := by
  unfold expSum
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- For `|α| ≤ π`, the norm of `e^{iα} - 1` is at least `2 |α| / π`. -/
private theorem le_norm_exp_sub_one {α : ℝ} (h : |α| ≤ π) :
    2 * |α| / π ≤ ‖cexp ((α : ℂ) * I) - 1‖ := by
  have hpi := Real.pi_pos
  have h1 : |α / 2| = |α| / 2 := by rw [abs_div, abs_two]
  have h2 : 2 / π * (|α| / 2) ≤ Real.sin (|α| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  rw [mul_comm (α : ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h1]; linarith), h1]
  calc 2 * |α| / π = 2 * (2 / π * (|α| / 2)) := by ring
    _ ≤ 2 * Real.sin (|α| / 2) := by linarith

/-- The exponential sum with `0 < |α| ≤ π` has norm at most `π / |α|`. -/
private theorem norm_expSum_le (M : ℕ) {α : ℝ} (h0 : α ≠ 0) (h1 : |α| ≤ π) :
    ‖expSum M α‖ ≤ π / |α| := by
  have hpi := Real.pi_pos
  have ha : 0 < |α| := abs_pos.2 h0
  have hw := le_norm_exp_sub_one h1
  have hpos : 0 < ‖cexp ((α : ℂ) * I) - 1‖ := lt_of_lt_of_le (by positivity) hw
  have hne : cexp ((α : ℂ) * I) ≠ 1 := fun h => by simp [h] at hpos
  have hg : expSum M α = (cexp ((α : ℂ) * I) ^ M - 1) / (cexp ((α : ℂ) * I) - 1) := by
    rw [← geom_sum_eq hne]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [hg, norm_div]
  have h4 : ‖cexp ((α : ℂ) * I) ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I]
    norm_num
  calc ‖cexp ((α : ℂ) * I) ^ M - 1‖ / ‖cexp ((α : ℂ) * I) - 1‖
      ≤ 2 / (2 * |α| / π) := by gcongr
    _ = π / |α| := by field_simp

/-- If `0 < ε ≤ 1`, `3 ≤ M` and `ε / (M + 1) ≤ |τ| ≤ π`, then the exponential sum of length `M` has
norm at most `(1 - ε ^ 2 / (32 π ^ 2)) M + 1`. -/
private theorem norm_expSum_le_of_far {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {M : ℕ} (hM : 3 ≤ M)
    {τ : ℝ} (h0 : ε / (M + 1) ≤ |τ|) (h1 : |τ| ≤ π) :
    ‖expSum M τ‖ ≤ (1 - ε ^ 2 / (32 * π ^ 2)) * M + 1 := by
  have hpi := Real.pi_pos
  have hM0 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hτ : 0 < |τ| := lt_of_lt_of_le (by positivity) h0
  have hτ0 : τ ≠ 0 := abs_pos.1 hτ
  have hc : ε ^ 2 / (32 * π ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  rcases le_or_gt (2 * π / M) |τ| with h | h
  · have h2 := norm_expSum_le M hτ0 h1
    have h3 : π / |τ| ≤ M / 2 := by
      rw [div_le_iff₀ hτ]
      rw [div_le_iff₀ (by positivity)] at h
      nlinarith
    nlinarith
  · obtain ⟨h', r, hr, hMr⟩ : ∃ h' r : ℕ, r ≤ 1 ∧ M = h' + h' + r :=
      ⟨M / 2, M % 2, by omega, by omega⟩
    have hh1 : (M : ℝ) + 1 ≤ 4 * h' := by exact_mod_cast (by omega : M + 1 ≤ 4 * h')
    have hh2 : 2 * (h' : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * h' ≤ M)
    have hh3 : (0 : ℝ) ≤ h' := Nat.cast_nonneg _
    have e1 : expSum M τ = expSum h' τ * (1 + cexp (((h' * τ : ℝ) : ℂ) * I)) +
        cexp ((((h' + h' : ℕ) * τ : ℝ) : ℂ) * I) * expSum r τ := by
      rw [hMr, expSum_add, expSum_add]; ring
    have e2 : ‖1 + cexp (((h' * τ : ℝ) : ℂ) * I)‖ = 2 * |Real.cos (h' * τ / 2)| := by
      have : 1 + cexp (((h' * τ : ℝ) : ℂ) * I) =
          cexp (((h' * τ / 2 : ℝ) : ℂ) * I) * ((2 * Real.cos (h' * τ / 2) : ℝ) : ℂ) := by
        push_cast
        rw [Complex.cos, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Complex.exp_add,
          ← Complex.exp_add, add_comm]
        congr 1
        · congr 1; ring
        · rw [← Complex.exp_zero]; congr 1; ring
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_two]
    have h3 : |h' * τ / 2| ≤ π / 2 := by
      rw [abs_div, abs_mul, abs_two, Nat.abs_cast]
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith
    have h4 : ε / 8 ≤ |h' * τ / 2| := by
      rw [abs_div, abs_mul, abs_two, Nat.abs_cast]
      rw [div_le_iff₀ (by positivity)] at h0
      nlinarith
    have h5 : |Real.cos (h' * τ / 2)| ≤ 1 - ε ^ 2 / (32 * π ^ 2) := by
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(abs_le.1 h3).1], (abs_le.1 h3).2⟩)]
      refine (Real.cos_le_one_sub_mul_cos_sq (by linarith)).trans ?_
      have h6 : (ε / 8) ^ 2 ≤ (h' * τ / 2) ^ 2 := by
        rw [← sq_abs (h' * τ / 2)]; gcongr
      have h7 : ε ^ 2 / (32 * π ^ 2) = 2 / π ^ 2 * (ε / 8) ^ 2 := by ring
      rw [h7]
      gcongr
    have h8 : ‖expSum r τ‖ ≤ 1 := (norm_expSum_le_card r τ).trans (by exact_mod_cast hr)
    rw [e1]
    calc _ ≤ ‖expSum h' τ‖ * (2 * |Real.cos (h' * τ / 2)|) + 1 * ‖expSum r τ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, e2, Complex.norm_exp_ofReal_mul_I]
      _ ≤ h' * (2 * (1 - ε ^ 2 / (32 * π ^ 2))) + 1 * 1 := by
          gcongr
          exact norm_expSum_le_card _ _
      _ ≤ _ := by nlinarith

/-! ### The limit and a uniform bound for the product of cosines -/

/-- Products of factors in `[-1, 1]` differ by at most the sum of the differences of the factors. -/
private theorem abs_prod_sub_prod_le (a b : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (m : ℕ) :
    |∏ j ∈ range m, a j - ∏ j ∈ range m, b j| ≤ ∑ j ∈ range m, |a j - b j| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : |∏ j ∈ range m, a j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ha j
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have h2 : (∏ j ∈ range m, a j) * a m - (∏ j ∈ range m, b j) * b m =
        (∏ j ∈ range m, a j - ∏ j ∈ range m, b j) * b m + (∏ j ∈ range m, a j) * (a m - b m) := by
      ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hb m)).trans ih) ?_
    exact mul_le_of_le_one_left (abs_nonneg _) h1

private theorem abs_cos_sub_exp_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 := by
  have h1 := Real.cos_bound hx
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  have h2 : |Real.exp (-(x ^ 2 / 2)) - 1 - -(x ^ 2 / 2)| ≤ (-(x ^ 2 / 2)) ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le (by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h4] at h1
  rw [abs_le] at h1 h2 ⊢
  have h5 : 0 ≤ x ^ 4 := by positivity
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- If `y` is bounded and the means of `y j ^ 2` over `j < m` tend to `σ`, then the products of
`cos (y j / √m)` over `j < m` tend to `exp (-σ / 2)`. -/
private theorem tendsto_prod_cos {y : ℕ → ℝ} {B σ : ℝ} (hB : ∀ j, |y j| ≤ B)
    (hσ : Tendsto (fun m : ℕ => (∑ j ∈ range m, y j ^ 2) / m) atTop (𝓝 σ)) :
    Tendsto (fun m : ℕ => ∏ j ∈ range m, Real.cos (y j / √m)) atTop (𝓝 (Real.exp (-(σ / 2)))) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : Tendsto (fun m : ℕ => ∏ j ∈ range m, Real.exp (-((y j / √m) ^ 2 / 2))) atTop
      (𝓝 (Real.exp (-(σ / 2)))) := by
    refine ((Real.continuous_exp.tendsto _).comp (hσ.div_const 2).neg).congr fun m => ?_
    rw [← Real.exp_sum, Function.comp_apply, sum_neg_distrib, sum_div, sum_div]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h2 : Tendsto (fun m : ℕ => ∏ j ∈ range m, Real.cos (y j / √m) -
      ∏ j ∈ range m, Real.exp (-((y j / √m) ^ 2 / 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (B ^ 4))
    filter_upwards [eventually_ge_atTop (max 1 ⌈B ^ 2⌉₊)] with m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hmB : B ^ 2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
    have hy (j : ℕ) : |y j / √m| ≤ 1 := by
      rw [abs_div, abs_of_pos hsq, div_le_one hsq]
      exact (hB j).trans (Real.le_sqrt_of_sq_le hmB)
    rw [Real.norm_eq_abs]
    refine (abs_prod_sub_prod_le _ _ (fun j => Real.abs_cos_le_one _) (fun j => ?_) m).trans ?_
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ (y j / √m) ^ 2 / 2 := by positivity
      linarith
    · calc ∑ j ∈ range m, |Real.cos (y j / √m) - Real.exp (-((y j / √m) ^ 2 / 2))|
          ≤ ∑ j ∈ range m, B ^ 4 / (m : ℝ) ^ 2 := by
            refine sum_le_sum fun j _ => (abs_cos_sub_exp_le (hy j)).trans ?_
            have h3 : (y j / √m) ^ 4 = |y j| ^ 4 / (m : ℝ) ^ 2 := by
              rw [div_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul (√(m : ℝ)),
                Real.sq_sqrt hm0.le, pow_mul |y j|, sq_abs]
            rw [h3]
            gcongr
            exact hB j
        _ = B ^ 4 / m := by
            rw [sum_const, card_range, nsmul_eq_mul]
            field_simp
  simpa using h2.add h1

/-- For angles in `[a, 2a]`, the sum of the squares of `phase z θ j + phase z' θ' j` over `j < M`
differs from `(M / 2) (‖z‖ ^ 2 + ‖z'‖ ^ 2)` by at most the sum of
`‖z‖ ‖z'‖ ‖expSum M (θ - θ')‖` and `(π / (2 a)) (‖z‖ ^ 2 + ‖z'‖ ^ 2)`. -/
private theorem abs_sum_phase_sq_sub_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc a (2 * a)) (hθ' : θ' ∈ Set.Icc a (2 * a)) (z z' : ℂ) (M : ℕ) :
    |∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2 - M / 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2)| ≤
      ‖z‖ * ‖z'‖ * ‖expSum M (θ - θ')‖ + π / (2 * a) * (‖z‖ ^ 2 + ‖z'‖ ^ 2) := by
  have hpi := Real.pi_gt_three
  have hg {α : ℝ} (h1 : 2 * a ≤ α) (h2 : α ≤ 4 * a) : ‖expSum M α‖ ≤ π / (2 * a) := by
    have h3 : |α| = α := abs_of_pos (by linarith)
    refine (norm_expSum_le M (by linarith : (0 : ℝ) < α).ne' (by rw [h3]; linarith)).trans ?_
    rw [h3]
    gcongr
  obtain ⟨h1, h2⟩ := hθ
  obtain ⟨h1', h2'⟩ := hθ'
  have g1 := hg (α := 2 * θ) (by linarith) (by linarith)
  have g2 := hg (α := θ + θ') (by linarith) (by linarith)
  have g3 := hg (α := 2 * θ') (by linarith) (by linarith)
  set K := π / (2 * a)
  have hK : 0 ≤ K := (norm_nonneg _).trans g1
  rw [sum_phase_sq]
  have e : ∀ A B C : ℝ, A + B + C - A = B + C := fun A B C => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
  · rw [abs_div, abs_two, div_le_iff₀ two_pos]
    refine (Complex.abs_re_le_norm _).trans ?_
    calc _ ≤ ‖z‖ ^ 2 * ‖expSum M (2 * θ)‖ + 2 * ‖z‖ * ‖z'‖ * ‖expSum M (θ + θ')‖ +
          ‖z'‖ ^ 2 * ‖expSum M (2 * θ')‖ := by
          refine (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          all_goals simp only [norm_mul, norm_pow, Complex.norm_two, le_refl]
      _ ≤ ‖z‖ ^ 2 * K + 2 * ‖z‖ * ‖z'‖ * K + ‖z'‖ ^ 2 * K := by gcongr
      _ ≤ K * (‖z‖ ^ 2 + ‖z'‖ ^ 2) * 2 := by nlinarith [sq_nonneg (‖z‖ - ‖z'‖)]

private theorem tendsto_sum_phase_sq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc a (2 * a)) (hθ' : θ' ∈ Set.Icc a (2 * a)) (hne : θ ≠ θ') (z z' : ℂ) :
    Tendsto (fun M : ℕ => (∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2) / M) atTop
      (𝓝 ((‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2)) := by
  have hpi := Real.pi_gt_three
  set K := ‖z‖ * ‖z'‖ * (π / |θ - θ'|) + π / (2 * a) * (‖z‖ ^ 2 + ‖z'‖ ^ 2)
  have h : Tendsto (fun M : ℕ => (∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2) / M -
      (‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 := abs_sum_phase_sq_sub_le ha ha1 hθ hθ' z z' M
    have h2 : ‖expSum M (θ - θ')‖ ≤ π / |θ - θ'| := by
      refine norm_expSum_le M (sub_ne_zero.2 hne) ?_
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have h3 : (∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2) / M - (‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2 =
        (∑ j ∈ range M, (phase z θ j + phase z' θ' j) ^ 2 - M / 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2)) / M := by
      field_simp
    rw [h3, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    gcongr
    refine h1.trans ?_
    simp only [K]
    gcongr
  have h' := h.add_const ((‖z‖ ^ 2 + ‖z'‖ ^ 2) / 2)
  simp only [sub_add_cancel, zero_add] at h'
  exact h'

/-- The product over `j < m` of `cos (Re (z e^{ijθ} + z' e^{ijθ'}) / √m)`. -/
private noncomputable def cosProd (m : ℕ) (θ θ' : ℝ) (z z' : ℂ) : ℝ :=
  ∏ j ∈ range m, Real.cos ((phase z θ j + phase z' θ' j) / √m)

/-- For distinct angles in `[a, 2a]`, `cosProd m θ θ' z z'` tends to
`exp (-(‖z‖ ^ 2 + ‖z'‖ ^ 2) / 4)`. -/
private theorem tendsto_cosProd {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc a (2 * a)) (hθ' : θ' ∈ Set.Icc a (2 * a)) (hne : θ ≠ θ') (z z' : ℂ) :
    Tendsto (fun m : ℕ => cosProd m θ θ' z z') atTop
      (𝓝 (Real.exp (-((‖z‖ ^ 2 + ‖z'‖ ^ 2) / 4)))) := by
  have h := tendsto_prod_cos (y := fun j => phase z θ j + phase z' θ' j) (B := ‖z‖ + ‖z'‖)
    (fun j => (abs_add_le _ _).trans (add_le_add (abs_phase_le _ _ _) (abs_phase_le _ _ _)))
    (tendsto_sum_phase_sq ha ha1 hθ hθ' hne z z')
  rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- A Gaussian bound for `cosProd m θ θ' z z'`, uniform over the angles in `[a, 2a]`, when `z' = 0`
or `ε / m ≤ |θ - θ'|`, and `(‖z‖ + ‖z'‖) 4a ≤ π √m`. -/
private theorem abs_cosProd_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Set.Icc a (2 * a), ∀ θ' ∈ Set.Icc a (2 * a), ∀ z z' : ℂ,
      (z' = 0 ∨ ε / m ≤ |θ - θ'|) → (‖z‖ + ‖z'‖) * (4 * a) ≤ π * √m →
      |cosProd m θ θ' z z'| ≤ Real.exp (-c * (‖z‖ ^ 2 + ‖z'‖ ^ 2)) := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  set c₀ := ε ^ 2 / (32 * π ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc₁ : c₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set K := 1 / 2 + π / (2 * a)
  refine ⟨c₀ / 8 * (2 * a / π) ^ 2 / (2 * π ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (⌈4 * K / c₀⌉₊ + 1))]
    with m hm θ hθ θ' hθ' z z' hfar hz
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by have := (le_max_left _ _).trans hm; omega⟩
  have hM3 : 3 ≤ M := by have := (le_max_left _ _).trans hm; omega
  have hMK : 4 * K / c₀ ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le_succ ((le_max_right _ _).trans hm))
  rw [div_le_iff₀ hc₀] at hMK
  have hM1 : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  have hm0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hmc : ((M + 1 : ℕ) : ℝ) = M + 1 := by push_cast; ring
  have hsq : 0 < √((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hm0
  have hch {t : ℝ} (ht : t ∈ Set.Icc a (2 * a)) :
      2 * a / π ≤ ‖cexp ((t : ℂ) * I) - 1‖ ∧ ‖cexp ((t : ℂ) * I) - 1‖ ≤ 2 * a := by
    have h1 : |t| = t := abs_of_pos (by linarith [ht.1])
    constructor
    · refine le_trans ?_ (le_norm_exp_sub_one (by rw [h1]; linarith [ht.2]))
      rw [h1]
      gcongr
      exact ht.1
    · rw [mul_comm (t : ℂ) I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, h1]
      exact ht.2
  set w := z * (cexp ((θ : ℂ) * I) - 1) with hw
  set w' := z' * (cexp ((θ' : ℂ) * I) - 1) with hw'
  have hstep (j : ℕ) : (phase z θ (j + 1) + phase z' θ' (j + 1)) / √((M + 1 : ℕ) : ℝ) -
      (phase z θ j + phase z' θ' j) / √((M + 1 : ℕ) : ℝ) =
      (phase w θ j + phase w' θ' j) / √((M + 1 : ℕ) : ℝ) := by
    rw [hw, hw', ← phase_succ_sub, ← phase_succ_sub]; ring
  have hwz : ‖w‖ ≤ ‖z‖ * (2 * a) := by
    rw [hw, norm_mul]; gcongr; exact (hch hθ).2
  have hwz' : ‖w'‖ ≤ ‖z'‖ * (2 * a) := by
    rw [hw', norm_mul]; gcongr; exact (hch hθ').2
  have hzw : (2 * a / π) ^ 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2) ≤ ‖w‖ ^ 2 + ‖w'‖ ^ 2 := by
    rw [hw, hw', norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 : (2 * a / π) ^ 2 ≤ ‖cexp ((θ : ℂ) * I) - 1‖ ^ 2 := by
      gcongr; exact (hch hθ).1
    have h2 : (2 * a / π) ^ 2 ≤ ‖cexp ((θ' : ℂ) * I) - 1‖ ^ 2 := by
      gcongr; exact (hch hθ').1
    nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖z'‖]
  have hprod := prod_abs_cos_le
    (fun j => (phase z θ j + phase z' θ' j) / √((M + 1 : ℕ) : ℝ)) M (fun j _ => by
      rw [hstep, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
      calc |phase w θ j + phase w' θ' j| ≤ ‖w‖ + ‖w'‖ :=
            (abs_add_le _ _).trans (add_le_add (abs_phase_le _ _ _) (abs_phase_le _ _ _))
        _ ≤ _ := by linarith)
  rw [cosProd, abs_prod]
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  have hq := abs_sum_phase_sq_sub_le ha ha1 hθ hθ' w w' M
  have hoff : ‖w‖ * ‖w'‖ * ‖expSum M (θ - θ')‖ ≤ ((1 - c₀) * M + 1) / 2 * (‖w‖ ^ 2 + ‖w'‖ ^ 2) := by
    have h0 : 0 ≤ (1 - c₀) * M + 1 := by nlinarith
    rcases hfar with h | h
    · have : w' = 0 := by rw [hw', h, zero_mul]
      rw [this, norm_zero]
      have : 0 ≤ ((1 - c₀) * M + 1) / 2 * (‖w‖ ^ 2 + 0 ^ 2) := by positivity
      linarith
    · have h1 : ‖expSum M (θ - θ')‖ ≤ (1 - c₀) * M + 1 := by
        refine norm_expSum_le_of_far hε hε1 hM3 (by rwa [hmc] at h) ?_
        rw [abs_le]
        constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
      calc ‖w‖ * ‖w'‖ * ‖expSum M (θ - θ')‖ ≤ ‖w‖ * ‖w'‖ * ((1 - c₀) * M + 1) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg h0 (sq_nonneg (‖w‖ - ‖w'‖))]
  have hlow : c₀ * M / 4 * (‖w‖ ^ 2 + ‖w'‖ ^ 2) ≤
      ∑ j ∈ range M, (phase w θ j + phase w' θ' j) ^ 2 := by
    have h1 := (abs_le.1 hq).1
    have h2 : 0 ≤ ‖w‖ ^ 2 + ‖w'‖ ^ 2 := by positivity
    have h3 : c₀ * M / 4 * (‖w‖ ^ 2 + ‖w'‖ ^ 2) ≤
        (M / 2 - ((1 - c₀) * M + 1) / 2 - π / (2 * a)) * (‖w‖ ^ 2 + ‖w'‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ h2
      simp only [K] at hMK
      linarith
    linarith
  have hsum : ∑ j ∈ range M, ((phase z θ (j + 1) + phase z' θ' (j + 1)) / √((M + 1 : ℕ) : ℝ) -
      (phase z θ j + phase z' θ' j) / √((M + 1 : ℕ) : ℝ)) ^ 2 =
      (∑ j ∈ range M, (phase w θ j + phase w' θ' j) ^ 2) / ((M + 1 : ℕ) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hstep, div_pow, Real.sq_sqrt hm0.le]
  rw [hsum, neg_mul, neg_div, neg_le_neg_iff, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀ hm0, hmc]
  calc c₀ / 8 * (2 * a / π) ^ 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2) * (M + 1)
      = c₀ / 8 * (M + 1) * ((2 * a / π) ^ 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2)) := by ring
    _ ≤ c₀ / 8 * (M + 1) * (‖w‖ ^ 2 + ‖w'‖ ^ 2) := by gcongr
    _ ≤ c₀ * M / 4 * (‖w‖ ^ 2 + ‖w'‖ ^ 2) := by
        gcongr
        nlinarith
    _ ≤ _ := hlow

/-! ### A band-limited function nonpositive outside the unit disc -/

/-- The function `max 0 (2π - |s|)`. -/
private noncomputable def tent (s : ℝ) : ℝ := max 0 (2 * π - |s|)

/-- The profile `sin (t / 2) - (t / 2) cos (t / 2)`. -/
private noncomputable def bump (t : ℝ) : ℝ := Real.sin (t / 2) - t / 2 * Real.cos (t / 2)

/-- The negative of the second derivative of `bump`. -/
private noncomputable def bumpCurv (t : ℝ) : ℝ := -(Real.sin (t / 2) / 4 + t / 8 * Real.cos (t / 2))

private theorem continuous_tent : Continuous tent := by unfold tent; fun_prop
private theorem continuous_bump : Continuous bump := by unfold bump; fun_prop
private theorem continuous_bumpCurv : Continuous bumpCurv := by unfold bumpCurv; fun_prop

private theorem tent_eq_zero {s : ℝ} (h : 2 * π ≤ |s|) : tent s = 0 :=
  max_eq_left (by linarith)

/-- If `H 0 = 0`, the Fourier integral of `H (tent s)` is a cosine integral over `[0, 2π]`. -/
private theorem integral_tent {H : ℝ → ℝ} (hH : Continuous H) (h0 : H 0 = 0) (u : ℝ) :
    ∫ s : ℝ, (H (tent s) : ℂ) * cexp (((s * u : ℝ) : ℂ) * I) =
      ((2 * ∫ s in (0 : ℝ)..(2 * π), H (2 * π - s) * Real.cos (s * u) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hc : Continuous fun s : ℝ => (H (tent s) : ℂ) * cexp (((s * u : ℝ) : ℂ) * I) := by
    have := continuous_tent
    fun_prop
  have hsupp : Function.support (fun s : ℝ => (H (tent s) : ℂ) * cexp (((s * u : ℝ) : ℂ) * I)) ⊆
      Set.Ioc (-(2 * π)) (2 * π) := by
    intro s hs
    by_contra h
    apply hs
    have : 2 * π ≤ |s| := by
      by_contra h'
      have := abs_lt.1 (not_le.1 h')
      exact h ⟨this.1, this.2.le⟩
    simp only [tent_eq_zero this, h0, ofReal_zero, zero_mul]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ s in (-(2 * π))..0, (H (tent s) : ℂ) * cexp (((s * u : ℝ) : ℂ) * I) =
      ∫ s in (0 : ℝ)..(2 * π), (H (tent s) : ℂ) * cexp (((-s * u : ℝ) : ℂ) * I) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [tent, abs_neg, neg_zero]
  rw [h1, ← intervalIntegral.integral_add
    ((by have := continuous_tent; fun_prop : Continuous fun s : ℝ =>
      (H (tent s) : ℂ) * cexp (((-s * u : ℝ) : ℂ) * I)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (by positivity)] at hs
  have ht : tent s = 2 * π - s := by
    rw [tent, abs_of_nonneg hs.1, max_eq_right (by linarith [hs.2])]
  simp only [ht]
  rw [neg_mul, ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- The Fourier integral of `bump (tent s)`. -/
private noncomputable def bumpHat (u : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..(2 * π), bump (2 * π - s) * Real.cos (s * u)

private theorem continuous_bumpHat : Continuous bumpHat := by
  unfold bumpHat
  have := continuous_bump
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  fun_prop

private theorem hasDerivAt_bump (t : ℝ) : HasDerivAt bump (t / 4 * Real.sin (t / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h : HasDerivAt bump _ t := (h1.sin).sub (h1.mul h1.cos)
  exact h.congr_deriv (by ring)

/-- The Fourier integral of `bump (tent s)` times `(1 / 4 - u ^ 2) ^ 2` is `(1 + cos (2πu)) / 2`. -/
private theorem bumpHat_identity (u : ℝ) :
    (1 / 4 - u ^ 2) ^ 2 * bumpHat u = (1 + Real.cos (2 * π * u)) / 2 := by
  have hpi := Real.pi_pos
  let P : ℝ → ℝ := fun s =>
    -(1 / 2) * (-(1 / 2) * Real.cos ((2 * π - s) / 2) * Real.cos (s * u) +
      u * Real.sin ((2 * π - s) / 2) * Real.sin (s * u)) -
    (1 / 4 - u ^ 2) * (-((2 * π - s) / 4 * Real.sin ((2 * π - s) / 2)) *
      Real.cos (s * u) + u * bump (2 * π - s) * Real.sin (s * u))
  have hP (s : ℝ) : HasDerivAt P
      ((1 / 4 - u ^ 2) ^ 2 * (bump (2 * π - s) * Real.cos (s * u))) s := by
    have e1 : HasDerivAt (fun s : ℝ => 2 * π - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 * π)
    have e2 : HasDerivAt (fun s : ℝ => s * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have e3 := e1.div_const 2
    have e4 := (hasDerivAt_bump (2 * π - s)).comp s e1
    have h : HasDerivAt P _ s := ((((e3.cos.const_mul (-(1 / 2))).mul e2.cos).add
      ((e3.sin.const_mul u).mul e2.sin)).const_mul (-(1 / 2))).sub
      ((((((e1.div_const 4).mul e3.sin).neg).mul e2.cos).add
        ((e4.const_mul u).mul e2.sin)).const_mul (1 / 4 - u ^ 2))
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, bump, Pi.neg_apply, Pi.mul_apply]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun s _ => hP s) (by
      have := continuous_bump
      exact (by fun_prop : Continuous fun s : ℝ =>
        (1 / 4 - u ^ 2) ^ 2 * (bump (2 * π - s) * Real.cos (s * u))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h2 : 2 * π / 2 = π := by ring
  simp only [P, sub_self, zero_div, sub_zero, h2, Real.sin_pi, Real.cos_pi, zero_mul, Real.sin_zero,
    Real.cos_zero, bump] at hint
  rw [bumpHat]
  calc _ = 2 * ((1 / 4 - u ^ 2) ^ 2 *
        ∫ s in (0 : ℝ)..(2 * π), bump (2 * π - s) * Real.cos (s * u)) := by ring
    _ = _ := by
      simp only [bump]
      rw [hint]
      ring

private theorem bumpHat_nonneg (u : ℝ) : 0 ≤ bumpHat u := by
  have hcl : IsClosed {u : ℝ | 0 ≤ bumpHat u} := isClosed_le continuous_const continuous_bumpHat
  have hd : Dense ({1 / 2, -(1 / 2)}ᶜ : Set ℝ) := (Set.toFinite _).countable.dense_compl ℝ
  have hsub : ({1 / 2, -(1 / 2)}ᶜ : Set ℝ) ⊆ {u : ℝ | 0 ≤ bumpHat u} := by
    intro u hu
    have h1 : 0 < (1 / 4 - u ^ 2) ^ 2 := by
      refine sq_pos_of_ne_zero fun h => hu ?_
      have : (u - 1 / 2) * (u + 1 / 2) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; exact Set.mem_singleton_iff.2 (by linarith)
    have h2 := bumpHat_identity u
    have h3 : 0 ≤ (1 + Real.cos (2 * π * u)) / 2 := by
      linarith [Real.neg_one_le_cos (2 * π * u)]
    exact nonneg_of_mul_nonneg_right (h2 ▸ h3) h1
  exact hcl.closure_subset_iff.2 hsub (hd u)

/-- The Fourier integral of `bumpCurv (tent s)` is `u ^ 2` times that of `bump (tent s)`. -/
private theorem bumpHat_second (u : ℝ) :
    2 * ∫ s in (0 : ℝ)..(2 * π), bumpCurv (2 * π - s) * Real.cos (s * u) =
      u ^ 2 * bumpHat u := by
  let P : ℝ → ℝ := fun s =>
    -(-((2 * π - s) / 4 * Real.sin ((2 * π - s) / 2)) *
      Real.cos (s * u) + u * bump (2 * π - s) * Real.sin (s * u))
  have hP (s : ℝ) : HasDerivAt P (bumpCurv (2 * π - s) * Real.cos (s * u) -
      u ^ 2 * (bump (2 * π - s) * Real.cos (s * u))) s := by
    have e1 : HasDerivAt (fun s : ℝ => 2 * π - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (2 * π)
    have e2 : HasDerivAt (fun s : ℝ => s * u) u s := by simpa using (hasDerivAt_id s).mul_const u
    have e3 := e1.div_const 2
    have e4 := (hasDerivAt_bump (2 * π - s)).comp s e1
    have h : HasDerivAt P _ s := ((((e1.div_const 4).mul e3.sin).neg.mul e2.cos).add
        ((e4.const_mul u).mul e2.sin)).neg
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, bump, bumpCurv, Pi.neg_apply, Pi.mul_apply]
    ring
  have hcA := continuous_bump
  have hcB := continuous_bumpCurv
  have i1 : IntervalIntegrable (fun s : ℝ => bumpCurv (2 * π - s) * Real.cos (s * u)) volume 0
      (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ => u ^ 2 * (bump (2 * π - s) * Real.cos (s * u)))
      volume 0 (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun s _ => hP s) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hint
  have h2 : 2 * π / 2 = π := by ring
  have hA0 : bump 0 = 0 := by simp [bump]
  simp only [P, sub_self, zero_div, sub_zero, h2, Real.sin_pi, zero_mul, Real.sin_zero, hA0,
    mul_zero, add_zero, neg_zero] at hint
  rw [bumpHat]
  linarith

/-- A continuous function on `ℂ`, vanishing for `‖z‖ > 3π`, whose Fourier integral is `phi δ`. -/
private noncomputable def rho (δ : ℝ) (z : ℂ) : ℝ :=
  bump (tent z.re) * bump (tent z.im) -
    δ * (bumpCurv (tent z.re) * bump (tent z.im) + bump (tent z.re) * bumpCurv (tent z.im))

/-- The function `(1 - δ ‖w‖ ^ 2) k(Re w) k(-Im w)` with `k = bumpHat`. For `δ = 1` it is
nonpositive where `1 ≤ ‖w‖`, and for `δ = -1` it bounds the absolute value of `phi 1`. -/
private noncomputable def phi (δ : ℝ) (w : ℂ) : ℝ :=
  (1 - δ * ‖w‖ ^ 2) * (bumpHat w.re * bumpHat (-w.im))

private theorem continuous_rho (δ : ℝ) : Continuous (rho δ) := by
  have := continuous_bump
  have := continuous_bumpCurv
  have := continuous_tent
  unfold rho
  fun_prop

private theorem continuous_phi (δ : ℝ) : Continuous (phi δ) := by
  have := continuous_bumpHat
  unfold phi
  fun_prop

private theorem bump_zero : bump 0 = 0 := by simp [bump]
private theorem bumpCurv_zero : bumpCurv 0 = 0 := by simp [bumpCurv]

private theorem rho_one_zero_pos : 0 < rho 1 0 := by
  have hpi := Real.pi_pos
  have h1 : 2 * π / 2 = π := by ring
  have h2 : tent 0 = 2 * π := by simp [tent, hpi.le]
  have h : rho 1 0 = π ^ 2 / 2 := by
    simp only [rho, Complex.zero_re, Complex.zero_im, h2, bump, bumpCurv, h1, Real.sin_pi,
      Real.cos_pi]
    ring
  rw [h]; positivity

private theorem two_pi_le_abs_re_or_im {z : ℂ} (h : 3 * π < ‖z‖) :
    2 * π ≤ |z.re| ∨ 2 * π ≤ |z.im| := by
  by_contra hc
  push Not at hc
  have h2 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
    rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [abs_nonneg z.re, abs_nonneg z.im, norm_nonneg z, Real.pi_pos]

private theorem rho_eq_zero (δ : ℝ) {z : ℂ} (h : 3 * π < ‖z‖) : rho δ z = 0 := by
  rcases two_pi_le_abs_re_or_im h with h1 | h1 <;>
    simp [rho, tent_eq_zero h1, bump_zero, bumpCurv_zero]

private theorem hasCompactSupport_rho (δ : ℝ) : HasCompactSupport (rho δ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (3 * π)) fun z hz =>
    rho_eq_zero δ (by simpa using hz)

private theorem integral_prod_tent {H₁ H₂ : ℝ → ℝ} (w : ℂ) :
    ∫ z : ℂ, ((H₁ (tent z.re) * H₂ (tent z.im) : ℝ) : ℂ) * cexp (((z * w).re : ℂ) * I) =
      (∫ s : ℝ, (H₁ (tent s) : ℂ) * cexp (((s * w.re : ℝ) : ℂ) * I)) *
        ∫ t : ℝ, (H₂ (tent t) : ℂ) * cexp (((t * -w.im : ℝ) : ℂ) * I) := by
  rw [← integral_prod_mul, ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Complex.measurableEquivRealProd_apply]
  have h : (((z * w).re : ℝ) : ℂ) * I =
      ((z.re * w.re : ℝ) : ℂ) * I + ((z.im * -w.im : ℝ) : ℂ) * I := by
    rw [Complex.mul_re]; push_cast; ring
  rw [h, Complex.exp_add]
  push_cast
  ring

/-- The Fourier integral of `rho δ` is `phi δ`. -/
private theorem integral_rho (δ : ℝ) (w : ℂ) :
    ∫ z : ℂ, (rho δ z : ℂ) * cexp (((z * w).re : ℂ) * I) = (phi δ w : ℂ) := by
  have hA := continuous_bump
  have hB := continuous_bumpCurv
  have ht := continuous_tent
  have hint {H₁ H₂ : ℝ → ℝ} (h1 : Continuous H₁) (h2 : Continuous H₂) (h1' : H₁ 0 = 0)
      (h2' : H₂ 0 = 0) : Integrable fun z : ℂ =>
        ((H₁ (tent z.re) * H₂ (tent z.im) : ℝ) : ℂ) * cexp (((z * w).re : ℂ) * I) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (3 * π)) fun z hz => ?_
    rcases two_pi_le_abs_re_or_im (by simpa using hz) with h4 | h4 <;>
      simp [tent_eq_zero h4, h1', h2']
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + (-w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  calc _ = ∫ z : ℂ, (((bump (tent z.re) * bump (tent z.im) : ℝ) : ℂ) * cexp (((z * w).re : ℂ) * I) -
        (δ : ℂ) * (((bumpCurv (tent z.re) * bump (tent z.im) : ℝ) : ℂ) *
            cexp (((z * w).re : ℂ) * I) +
          ((bump (tent z.re) * bumpCurv (tent z.im) : ℝ) : ℂ) * cexp (((z * w).re : ℂ) * I))) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [rho]
        push_cast
        ring
    _ = _ := by
        have hBA := hint hB hA bumpCurv_zero bump_zero
        have hAB := hint hA hB bump_zero bumpCurv_zero
        have hsum : Integrable fun z : ℂ =>
            (δ : ℂ) * (((bumpCurv (tent z.re) * bump (tent z.im) : ℝ) : ℂ) *
                cexp (((z * w).re : ℂ) * I) +
              ((bump (tent z.re) * bumpCurv (tent z.im) : ℝ) : ℂ) * cexp (((z * w).re : ℂ) * I)) :=
          (hBA.add hAB).const_mul _
        rw [integral_sub (hint hA hA bump_zero bump_zero) hsum, integral_const_mul,
          integral_add hBA hAB, integral_prod_tent, integral_prod_tent, integral_prod_tent,
          integral_tent hA bump_zero, integral_tent hA bump_zero, integral_tent hB bumpCurv_zero,
          integral_tent hB bumpCurv_zero, bumpHat_second, bumpHat_second, phi, h2]
        simp only [← bumpHat.eq_1]
        push_cast
        ring

/-- The Fourier integral of `rho δ (z / √m)` at `w / √m` is `m * phi δ w`. -/
private theorem integral_rho_scaled (δ : ℝ) (m : ℕ) (w : ℂ) :
    ∫ z : ℂ, (rho δ ((√m)⁻¹ • z) : ℂ) * cexp ((((z * w).re / √m : ℝ) : ℂ) * I) =
      ((m * phi δ w : ℝ) : ℂ) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ)
    (fun z : ℂ => (rho δ z : ℂ) * cexp (((z * w).re : ℂ) * I)) (Real.sqrt_nonneg (m : ℝ))
  rw [integral_rho, Complex.finrank_real_complex, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  rw [ofReal_mul, ofReal_natCast, ← h.trans (by simp : _ = (m : ℂ) * (phi δ w : ℂ))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : ((√(m : ℝ))⁻¹ • z * w).re = (z * w).re / √m := by
    rw [smul_mul_assoc, Complex.smul_re, smul_eq_mul]; ring
  simp only [h1]

private theorem abs_phi_le_phi (w : ℂ) : |phi 1 w| ≤ phi (-1) w := by
  have h := mul_nonneg (bumpHat_nonneg w.re) (bumpHat_nonneg (-w.im))
  rw [phi, phi, abs_mul, abs_of_nonneg h]
  refine mul_le_mul_of_nonneg_right ?_ h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖w‖]

private theorem phi_nonpos {w : ℂ} (hw : 1 ≤ ‖w‖) : phi 1 w ≤ 0 := by
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (bumpHat_nonneg _) (bumpHat_nonneg _))
  nlinarith

private theorem exists_abs_phi_le : ∃ K, ∀ w, |phi 1 w| ≤ K := by
  refine ⟨∫ z : ℂ, |rho 1 z|, fun w => ?_⟩
  have h := norm_integral_le_integral_norm (μ := (volume : Measure ℂ))
    fun z : ℂ => (rho 1 z : ℂ) * cexp (((z * w).re : ℂ) * I)
  rw [integral_rho, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ### Moments over the sign vectors -/

/-- The value at `e^{iθ}` of the polynomial with sign vector `ε` of length `m`. -/
private noncomputable def evalExp {m : ℕ} (ε : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ j, (sgn (ε j) : ℂ) * cexp (((j * θ : ℝ) : ℂ) * I)

private theorem continuous_evalExp {m : ℕ} (ε : Fin m → Bool) : Continuous (evalExp ε) := by
  unfold evalExp; fun_prop

private theorem continuous_phase (θ : ℝ) (j : ℕ) : Continuous fun z => phase z θ j := by
  unfold phase; fun_prop

private theorem phase_zero (θ : ℝ) (j : ℕ) : phase 0 θ j = 0 := by simp [phase]

private theorem continuous_cosProd (m : ℕ) (θ θ' : ℝ) :
    Continuous fun p : ℂ × ℂ => cosProd m θ θ' p.1 p.2 := by
  have h (θ : ℝ) (j : ℕ) := continuous_phase θ j
  unfold cosProd
  refine continuous_finsetProd _ fun j _ => Real.continuous_cos.comp ?_
  exact (((h θ j).comp continuous_fst).add ((h θ' j).comp continuous_snd)).div_const _

private theorem continuous_cosProd_zero (m : ℕ) (θ θ' : ℝ) :
    Continuous fun z : ℂ => cosProd m θ θ' z 0 := by
  unfold cosProd
  refine continuous_finsetProd _ fun j _ => Real.continuous_cos.comp ?_
  exact ((continuous_phase θ j).add continuous_const).div_const _

private theorem cosProd_zero (m : ℕ) (θ θ' θ'' : ℝ) (z : ℂ) :
    cosProd m θ θ' z 0 = cosProd m θ θ'' z 0 := by
  simp only [cosProd, phase_zero]

private theorem re_mul_evalExp {m : ℕ} (z : ℂ) (ε : Fin m → Bool) (θ : ℝ) :
    (z * evalExp ε θ).re = ∑ j : Fin m, sgn (ε j) * phase z θ j := by
  rw [evalExp, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase, ← Complex.re_ofReal_mul]
  congr 1
  ring

/-- The sum over the sign vectors of the product of two exponentials is `2 ^ m` times `cosProd`. -/
private theorem sum_exp_evalExp (m : ℕ) (θ θ' : ℝ) (z z' : ℂ) :
    ∑ ε : Fin m → Bool, cexp ((((z * evalExp ε θ).re / √m : ℝ) : ℂ) * I) *
      cexp ((((z' * evalExp ε θ').re / √m : ℝ) : ℂ) * I) =
        ((2 ^ m * cosProd m θ θ' z z' : ℝ) : ℂ) := by
  rw [cosProd, prod_range fun j => Real.cos ((phase z θ j + phase z' θ' j) / √m), ← sum_exp_sign]
  refine sum_congr rfl fun ε _ => ?_
  rw [← Complex.exp_add, ← add_mul, ← ofReal_add, re_mul_evalExp, re_mul_evalExp, ← add_div,
    ← sum_add_distrib, sum_div]
  congr 4
  funext j
  ring

private theorem integrable_rho_scaled (δ : ℝ) {m : ℕ} (hm : 0 < m) (w : ℂ) :
    Integrable fun z : ℂ =>
      (rho δ ((√m)⁻¹ • z) : ℂ) * cexp ((((z * w).re / √m : ℝ) : ℂ) * I) := by
  have hρ := continuous_rho δ
  have hs : (√(m : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hm)).ne'
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  have h1 : HasCompactSupport fun z : ℂ => rho δ ((√(m : ℝ))⁻¹ • z) :=
    (hasCompactSupport_rho δ).comp_smul hs
  exact (h1.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero).mul_right

/-- The first moment of `m * phi δ (evalExp ε θ)` over the sign vectors. -/
private theorem sum_phi_evalExp (δ : ℝ) {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    ∑ ε : Fin m → Bool, m * phi δ (evalExp ε θ) =
      2 ^ m * ∫ z : ℂ, rho δ ((√m)⁻¹ • z) * cosProd m θ θ z 0 := by
  apply ofReal_injective
  rw [ofReal_sum]
  simp_rw [← integral_rho_scaled]
  rw [← integral_finsetSum _ fun ε _ => integrable_rho_scaled δ hm _, ofReal_mul,
    ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h := sum_exp_evalExp m θ θ z 0
  simp only [zero_mul, Complex.zero_re, zero_div, ofReal_zero, Complex.exp_zero, mul_one] at h
  simp only
  rw [← mul_sum, h]
  push_cast
  ring

/-- The mixed second moment of `m * phi 1 (evalExp ε θ)` at two angles. -/
private theorem sum_phi_evalExp_mul {m : ℕ} (hm : 0 < m) (θ θ' : ℝ) :
    ∑ ε : Fin m → Bool, m * phi 1 (evalExp ε θ) * (m * phi 1 (evalExp ε θ')) =
      2 ^ m * ∫ p : ℂ × ℂ, rho 1 ((√m)⁻¹ • p.1) * rho 1 ((√m)⁻¹ • p.2) *
        cosProd m θ θ' p.1 p.2 := by
  apply ofReal_injective
  rw [ofReal_sum]
  simp_rw [ofReal_mul (_ * _) (_ * _), ← integral_rho_scaled, ← integral_prod_mul]
  rw [← integral_finsetSum _ fun ε _ =>
      (integrable_rho_scaled 1 hm _).mul_prod (integrable_rho_scaled 1 hm _), ofReal_mul,
    ← integral_complex_ofReal, ← integral_const_mul, Measure.volume_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have h := sum_exp_evalExp m θ θ' p.1 p.2
  calc _ = ((rho 1 ((√m)⁻¹ • p.1) : ℂ) * (rho 1 ((√m)⁻¹ • p.2) : ℂ)) *
        ∑ ε : Fin m → Bool, cexp ((((p.1 * evalExp ε θ).re / √m : ℝ) : ℂ) * I) *
          cexp ((((p.2 * evalExp ε θ').re / √m : ℝ) : ℂ) * I) := by
        rw [mul_sum]
        refine sum_congr rfl fun ε _ => ?_
        ring
    _ = _ := by
        rw [h]
        push_cast
        ring

private theorem integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := c)
    (by simpa using hc) 0 0).norm
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Complex.norm_exp, zero_mul, add_zero]
  congr 1
  rw [← ofReal_neg, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- The interval of angles `[1 / 24, 1 / 12]`. -/
private noncomputable def arc : Set ℝ := Set.Icc (1 / 24) (2 * (1 / 24))

private theorem exists_abs_rho_le (δ : ℝ) : ∃ R, 0 ≤ R ∧ ∀ z, |rho δ z| ≤ R := by
  obtain ⟨R, hR⟩ := (continuous_rho δ).bounded_above_of_compact_support (hasCompactSupport_rho δ)
  exact ⟨R, (norm_nonneg _).trans (hR 0), hR⟩

private theorem norm_le_of_rho_ne_zero {δ : ℝ} {m : ℕ} (hm : 0 < m) {z : ℂ}
    (h : rho δ ((√m)⁻¹ • z) ≠ 0) : ‖z‖ ≤ 3 * π * √m := by
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  by_contra hc
  refine h (rho_eq_zero δ ?_)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, ← div_eq_inv_mul, lt_div_iff₀ hs]
  exact not_le.1 hc

/-- A Gaussian bound for the integrand of the first moment, uniform in the angle. -/
private theorem bound_first (δ : ℝ) : ∃ c > 0, ∃ R, 0 ≤ R ∧ ∀ᶠ m : ℕ in atTop, ∀ θ ∈ arc, ∀ z : ℂ,
    |rho δ ((√m)⁻¹ • z) * cosProd m θ θ z 0| ≤ R * Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨c, hc, h⟩ := abs_cosProd_le (a := 1 / 24) (by norm_num) (by norm_num) one_pos le_rfl
  obtain ⟨R, hR0, hR⟩ := exists_abs_rho_le δ
  refine ⟨c, hc, R, hR0, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0 θ hθ z
  rcases eq_or_ne (rho δ ((√(m : ℝ))⁻¹ • z)) 0 with h0 | h0
  · rw [h0, zero_mul, abs_zero]; positivity
  · have h1 := norm_le_of_rho_ne_zero hm0 h0
    have h2 := hm θ hθ θ hθ z 0 (Or.inl rfl) (by
      rw [norm_zero]
      nlinarith [Real.sqrt_nonneg (m : ℝ), Real.pi_pos, mul_nonneg Real.pi_pos.le
        (Real.sqrt_nonneg (m : ℝ))])
    rw [abs_mul]
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h2
    exact mul_le_mul (hR _) h2 (abs_nonneg _) hR0

/-- A Gaussian bound for the integrand of the second moment, uniform over the pairs of angles at
distance at least `ε / m`. -/
private theorem bound_second {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ c > 0, ∃ R, 0 ≤ R ∧
    ∀ᶠ m : ℕ in atTop, ∀ θ ∈ arc, ∀ θ' ∈ arc, ε / m ≤ |θ - θ'| → ∀ p : ℂ × ℂ,
    |rho 1 ((√m)⁻¹ • p.1) * rho 1 ((√m)⁻¹ • p.2) * cosProd m θ θ' p.1 p.2| ≤
      R * Real.exp (-c * ‖p.1‖ ^ 2) * (R * Real.exp (-c * ‖p.2‖ ^ 2)) := by
  obtain ⟨c, hc, h⟩ := abs_cosProd_le (a := 1 / 24) (by norm_num) (by norm_num) hε hε1
  obtain ⟨R, hR0, hR⟩ := exists_abs_rho_le 1
  refine ⟨c, hc, R, hR0, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0 θ hθ θ' hθ' hfar p
  rcases eq_or_ne (rho 1 ((√(m : ℝ))⁻¹ • p.1)) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul, abs_zero]; positivity
  rcases eq_or_ne (rho 1 ((√(m : ℝ))⁻¹ • p.2)) 0 with h0' | h0'
  · rw [h0', mul_zero, zero_mul, abs_zero]; positivity
  have h1 := norm_le_of_rho_ne_zero hm0 h0
  have h1' := norm_le_of_rho_ne_zero hm0 h0'
  have h2 := hm θ hθ θ' hθ' p.1 p.2 (Or.inr hfar) (by nlinarith)
  rw [abs_mul, abs_mul]
  calc _ ≤ R * R * Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
        gcongr
        · exact hR _
        · exact hR _
    _ = _ := by rw [mul_add, Real.exp_add]; ring

private theorem tendsto_rho_scaled (δ : ℝ) (z : ℂ) :
    Tendsto (fun m : ℕ => rho δ ((√m)⁻¹ • z)) atTop (𝓝 (rho δ 0)) := by
  refine ((continuous_rho δ).tendsto 0).comp ?_
  have h : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using h.smul_const z

/-- The integral of `rho 1 0 * exp (-‖z‖ ^ 2 / 4)` over `ℂ`, the limit of the first moment. -/
private noncomputable def dens : ℝ := ∫ z : ℂ, rho 1 0 * Real.exp (-(‖z‖ ^ 2 / 4))

private theorem dens_pos : 0 < dens := by
  rw [dens, integral_const_mul]
  refine mul_pos rho_one_zero_pos (integral_exp_pos ?_)
  refine (integrable_gauss (c := 1 / 4) (by norm_num)).congr (Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  ring

/-- The first moment at an angle of `arc` tends to `dens`. -/
private theorem tendsto_first {θ : ℝ} (hθ : θ ∈ arc) :
    Tendsto (fun m : ℕ => ∫ z : ℂ, rho 1 ((√m)⁻¹ • z) * cosProd m θ θ z 0) atTop (𝓝 dens) := by
  obtain ⟨c, hc, R, hR, h⟩ := bound_first 1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => R * Real.exp (-c * ‖z‖ ^ 2)) ?_ ?_ ((integrable_gauss hc).const_mul R) ?_
  · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
    have h1 := continuous_rho 1
    have h2 := continuous_cosProd_zero m θ θ
    fun_prop
  · filter_upwards [h] with m hm
    exact Eventually.of_forall fun z => hm θ hθ z
  · refine Eventually.of_forall fun z => (tendsto_rho_scaled 1 z).mul ?_
    obtain ⟨θ', hθ', hne⟩ : ∃ θ' ∈ arc, θ ≠ θ' := by
      rcases eq_or_ne θ (1 / 24) with h | h
      · exact ⟨2 * (1 / 24), ⟨by norm_num, le_rfl⟩, by rw [h]; norm_num⟩
      · exact ⟨1 / 24, ⟨le_rfl, by norm_num⟩, h⟩
    have h1 := tendsto_cosProd (a := 1 / 24) (by norm_num) (by norm_num) hθ hθ' hne z 0
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h1
    exact h1.congr fun m => cosProd_zero m θ θ' θ z

/-- The mixed second moment at two distinct angles of `arc` tends to `dens ^ 2`. -/
private theorem tendsto_second {θ θ' : ℝ} (hθ : θ ∈ arc) (hθ' : θ' ∈ arc) (hne : θ ≠ θ') :
    Tendsto (fun m : ℕ => ∫ p : ℂ × ℂ, rho 1 ((√m)⁻¹ • p.1) * rho 1 ((√m)⁻¹ • p.2) *
      cosProd m θ θ' p.1 p.2) atTop (𝓝 (dens * dens)) := by
  obtain ⟨c, hc, R, hR, h⟩ := bound_second one_pos le_rfl
  have hdens : dens * dens = ∫ p : ℂ × ℂ, rho 1 0 * Real.exp (-(‖p.1‖ ^ 2 / 4)) *
      (rho 1 0 * Real.exp (-(‖p.2‖ ^ 2 / 4))) := by
    rw [Measure.volume_eq_prod]
    exact (integral_prod_mul (fun z : ℂ => rho 1 0 * Real.exp (-(‖z‖ ^ 2 / 4)))
      fun z : ℂ => rho 1 0 * Real.exp (-(‖z‖ ^ 2 / 4))).symm
  rw [hdens]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℂ × ℂ => R * Real.exp (-c * ‖p.1‖ ^ 2) * (R * Real.exp (-c * ‖p.2‖ ^ 2))) ?_ ?_
    (((integrable_gauss hc).const_mul R).mul_prod ((integrable_gauss hc).const_mul R)) ?_
  · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
    have h1 := continuous_rho 1
    have h2 := continuous_cosProd m θ θ'
    fun_prop
  · have h0 : 0 < |θ - θ'| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) < |θ - θ'| :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).eventually_lt_const h0
    filter_upwards [h, h1] with m hm hm1
    exact Eventually.of_forall fun p => hm θ hθ θ' hθ' hm1.le p
  · refine Eventually.of_forall fun p => ?_
    have h1 := ((tendsto_rho_scaled 1 p.1).mul (tendsto_rho_scaled 1 p.2)).mul
      (tendsto_cosProd (a := 1 / 24) (by norm_num) (by norm_num) hθ hθ' hne p.1 p.2)
    convert h1 using 2
    rw [show -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4) = -(‖p.1‖ ^ 2 / 4) + -(‖p.2‖ ^ 2 / 4) by ring,
      Real.exp_add]
    ring

/-! ### Integrals over the square of angles -/

/-- The part of the square `[a, b] ^ 2` with `|p.1 - p.2| < δ` has area at most `2 δ |b - a|`. -/
private theorem volume_strip_le (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)).real {p : ℝ × ℝ | |p.1 - p.2| < δ} ≤
      2 * δ * |b - a| := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| < δ} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h : (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) {p : ℝ × ℝ | |p.1 - p.2| < δ} ≤
      ENNReal.ofReal (2 * δ * |b - a|) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.prod_apply hmeas]
    calc _ ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (2 * δ) := by
          refine lintegral_mono fun x => ?_
          have h1 : Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| < δ} = Metric.ball x δ := by
            ext y
            simp [Real.dist_eq, abs_sub_comm]
          rw [h1]
          exact (Measure.restrict_apply_le _ _).trans (Real.volume_ball x δ).le
      _ ≤ _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Let `g m` be continuous on the plane, bounded on the square `[a, b] ^ 2` by `C m` for large `m`,
and for each `ε ∈ (0, 1]` bounded for large `m` where `ε / m ≤ |p.1 - p.2|`. If `g m` tends to `ℓ`
off the diagonal, then the integrals of `g m` over the square tend to that of `ℓ`. -/
private theorem tendsto_integral_square {a b ℓ C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℝ × ℝ → ℝ}
    (hg : ∀ m, Continuous (g m))
    (h1 : ∀ᶠ m : ℕ in atTop, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc a b, |g m p| ≤ C * m)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C' : ℝ, ∀ᶠ m : ℕ in atTop, ∀ p ∈ Set.Icc a b ×ˢ Set.Icc a b,
      ε / m ≤ |p.1 - p.2| → |g m p| ≤ C')
    (h3 : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc a b, p.1 ≠ p.2 → Tendsto (fun m => g m p) atTop (𝓝 ℓ)) :
    Tendsto (fun m => ∫ p in Set.Icc a b ×ˢ Set.Icc a b, g m p) atTop
      (𝓝 (∫ _ in Set.Icc a b ×ˢ Set.Icc a b, ℓ)) := by
  set S := Set.Icc a b ×ˢ Set.Icc a b
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hScomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hScomp.measure_lt_top⟩
  -- almost every point is off the diagonal
  have hdiag : ∀ᵐ p ∂(volume.restrict S), p.1 ≠ p.2 := by
    refine ae_restrict_of_ae ?_
    have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst
      measurable_snd
    have : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hd]
      refine Eventually.of_forall fun x => ?_
      have h : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [h, measure_singleton]
    rw [ae_iff]
    simpa using this
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨ε, hε, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * C * |b - a| * ε < η / 2 := by
    have h0 : 0 ≤ 2 * C * |b - a| := by positivity
    refine ⟨min 1 (η / (2 * (2 * C * |b - a| + 1))), by positivity, min_le_left _ _, ?_⟩
    calc 2 * C * |b - a| * min 1 (η / (2 * (2 * C * |b - a| + 1)))
        ≤ 2 * C * |b - a| * (η / (2 * (2 * C * |b - a| + 1))) := by gcongr; exact min_le_right _ _
      _ < (2 * C * |b - a| + 1) * (η / (2 * (2 * C * |b - a| + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  obtain ⟨C', hC'⟩ := h2 ε hε hε1
  let F : ℕ → Set (ℝ × ℝ) := fun m => {p | |p.1 - p.2| < ε / m}
  have hF (m : ℕ) : MeasurableSet (F m) := measurableSet_lt (by fun_prop) measurable_const
  have hint (m : ℕ) : IntegrableOn (g m) S := (hg m).continuousOn.integrableOn_compact hScomp
  -- the part far from the diagonal
  have hfar : Tendsto (fun m => ∫ p in S, (F m)ᶜ.indicator (g m) p) atTop (𝓝 (∫ _ in S, ℓ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |C'|) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun m =>
        ((hg m).aestronglyMeasurable).indicator (hF m).compl
    · filter_upwards [hC'] with m hm
      filter_upwards [ae_restrict_mem hS] with p hp
      by_cases hpF : p ∈ F m
      · rw [Set.indicator_of_notMem (by simpa using hpF), norm_zero]; exact abs_nonneg _
      · rw [Set.indicator_of_mem hpF]
        exact (hm p hp (not_lt.1 hpF)).trans (le_abs_self _)
    · filter_upwards [ae_restrict_mem hS, hdiag] with p hp hne
      refine (h3 p hp hne).congr' ?_
      have h0 : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hne)
      filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat ε).eventually_lt_const h0] with m hm
      rw [Set.indicator_of_mem]
      exact not_lt.2 hm.le
  rw [Metric.tendsto_atTop'] at hfar
  obtain ⟨m₀, hm₀⟩ := hfar (η / 2) (by positivity)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 h1
  refine ⟨max m₀ m₁, fun m hm => ?_⟩
  have hm0 : m₀ < m := (le_max_left _ _).trans_lt hm
  have hm1 : m₁ ≤ m := (le_max_right _ _).trans hm.le
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hsplit : ∫ p in S, g m p = (∫ p in S, (F m)ᶜ.indicator (g m) p) +
      ∫ p in F m, g m p ∂(volume.restrict S) := by
    rw [integral_indicator (hF m).compl, add_comm, integral_add_compl (hF m) (hint m)]
  have hnear : |∫ p in F m, g m p ∂(volume.restrict S)| < η / 2 := by
    have h4 : ‖∫ p in F m, g m p ∂(volume.restrict S)‖ ≤
        C * m * (volume.restrict S).real (F m) := by
      refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_restrict_mem hS] with p hp
      exact hm₁ m hm1 p hp
    rw [Real.norm_eq_abs] at h4
    refine h4.trans_lt (lt_of_le_of_lt ?_ hεη)
    calc C * m * (volume.restrict S).real (F m) ≤ C * m * (2 * (ε / m) * |b - a|) := by
          gcongr
          exact volume_strip_le a b (by positivity)
      _ = 2 * C * |b - a| * ε := by field_simp
  have h5 := hm₀ m hm0
  rw [Real.dist_eq] at h5 ⊢
  rw [hsplit]
  calc _ = |((∫ p in S, (F m)ᶜ.indicator (g m) p) - ∫ _ in S, ℓ) +
        ∫ p in F m, g m p ∂(volume.restrict S)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < η := by linarith

/-! ### The proportion of sign vectors -/

/-- The average over the sign vectors of the product of `m * phi 1 (evalExp ε θ)` at two angles. -/
private noncomputable def corr (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, m * phi 1 (evalExp ε p.1) * (m * phi 1 (evalExp ε p.2))

private theorem continuous_corr (m : ℕ) : Continuous (corr m) := by
  have h1 := continuous_phi 1
  have h2 (ε : Fin m → Bool) := continuous_evalExp ε
  unfold corr
  fun_prop

private theorem corr_eq {m : ℕ} (hm : 0 < m) (θ θ' : ℝ) :
    corr m (θ, θ') = ∫ p : ℂ × ℂ, rho 1 ((√m)⁻¹ • p.1) * rho 1 ((√m)⁻¹ • p.2) *
      cosProd m θ θ' p.1 p.2 := by
  rw [corr, sum_phi_evalExp_mul hm, inv_mul_cancel_left₀ (by positivity)]

private theorem mean_eq (δ : ℝ) {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, m * phi δ (evalExp ε θ) =
      ∫ z : ℂ, rho δ ((√m)⁻¹ • z) * cosProd m θ θ z 0 := by
  rw [sum_phi_evalExp δ hm, inv_mul_cancel_left₀ (by positivity)]

private theorem abs_mean_le (δ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ θ ∈ arc,
    |(2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, m * phi δ (evalExp ε θ)| ≤ C := by
  obtain ⟨c, hc, R, hR, h⟩ := bound_first δ
  refine ⟨∫ z : ℂ, R * Real.exp (-c * ‖z‖ ^ 2), integral_nonneg fun z => by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0 θ hθ
  rw [mean_eq δ hm0, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_gauss hc).const_mul R)
    (Eventually.of_forall fun z => hm θ hθ z)

private theorem abs_corr_le_of_far (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ p ∈ arc ×ˢ arc, ε / m ≤ |p.1 - p.2| → |corr m p| ≤ C := by
  obtain ⟨c, hc, R, hR, h⟩ := bound_second hε hε1
  refine ⟨∫ p : ℂ × ℂ, R * Real.exp (-c * ‖p.1‖ ^ 2) * (R * Real.exp (-c * ‖p.2‖ ^ 2)), ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0 p hp hfar
  rw [show p = (p.1, p.2) from rfl, corr_eq hm0, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    (((integrable_gauss hc).const_mul R).mul_prod ((integrable_gauss hc).const_mul R))
    (Eventually.of_forall fun q => hm p.1 hp.1 p.2 hp.2 hfar q)

private theorem abs_corr_le : ∃ C, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ p ∈ arc ×ˢ arc,
    |corr m p| ≤ C * m := by
  obtain ⟨K, hK⟩ := exists_abs_phi_le
  obtain ⟨C, hC, h⟩ := abs_mean_le (-1)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ⟨C * K, by positivity, ?_⟩
  filter_upwards [h] with m hm p hp
  have h1 := (le_abs_self _).trans (hm p.1 hp.1)
  calc |corr m p| ≤ (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, m * phi (-1) (evalExp ε p.1) * (m * K) := by
        rw [corr, abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun ε _ => ?_)) (by positivity)
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast]
        gcongr
        · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (abs_phi_le_phi _))
        · exact abs_phi_le_phi _
        · exact hK _
    _ = (2 ^ m)⁻¹ * (∑ ε : Fin m → Bool, m * phi (-1) (evalExp ε p.1)) * (m * K) := by
        rw [← sum_mul, mul_assoc]
    _ ≤ C * (m * K) := by gcongr
    _ = C * K * m := by ring

/-- The integral of `m * phi 1 (evalExp ε θ)` over the angles of `arc`. -/
private noncomputable def total {m : ℕ} (ε : Fin m → Bool) : ℝ :=
  ∫ θ in arc, m * phi 1 (evalExp ε θ)

private theorem isCompact_arc : IsCompact arc := isCompact_Icc

private theorem integrableOn_total {m : ℕ} (ε : Fin m → Bool) :
    IntegrableOn (fun θ => m * phi 1 (evalExp ε θ)) arc := by
  have h1 := continuous_phi 1
  have h2 := continuous_evalExp ε
  have h : Continuous fun θ => m * phi 1 (evalExp ε θ) := by fun_prop
  exact h.continuousOn.integrableOn_compact isCompact_arc

/-- The mean of `total` over the sign vectors tends to the integral of `dens` over `arc`. -/
private theorem tendsto_mean_total :
    Tendsto (fun m : ℕ => (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε) atTop
      (𝓝 (∫ _ in arc, dens)) := by
  have h : ∀ m : ℕ, (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε =
      ∫ θ in arc, (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, m * phi 1 (evalExp ε θ) := fun m => by
    rw [integral_const_mul, integral_finsetSum _ fun ε _ => integrableOn_total ε]
    rfl
  simp_rw [h]
  obtain ⟨C, hC, hb⟩ := abs_mean_le 1
  have : IsFiniteMeasure (volume.restrict arc) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isCompact_arc.measure_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
    have h1 := continuous_phi 1
    have h2 (ε : Fin m → Bool) := continuous_evalExp ε
    fun_prop
  · filter_upwards [hb] with m hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact hm θ hθ
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    refine (tendsto_first hθ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (mean_eq 1 hm θ).symm

/-- The mean of `total ^ 2` over the sign vectors tends to the square of the limit of the mean. -/
private theorem tendsto_mean_total_sq :
    Tendsto (fun m : ℕ => (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε ^ 2) atTop
      (𝓝 ((∫ _ in arc, dens) ^ 2)) := by
  have h : ∀ m : ℕ, (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε ^ 2 = ∫ p in arc ×ˢ arc, corr m p := by
    intro m
    simp only [corr]
    rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_finsetSum _
      fun ε _ => (integrableOn_total ε).mul_prod (integrableOn_total ε)]
    congr 1
    refine sum_congr rfl fun ε _ => ?_
    rw [pow_two, total, ← integral_prod_mul]
  simp_rw [h]
  have hlim : (∫ _ in arc, dens) ^ 2 = ∫ _ in arc ×ˢ arc, dens * dens := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, pow_two, ← integral_prod_mul]
  rw [hlim]
  obtain ⟨C, hC, h1⟩ := abs_corr_le
  refine tendsto_integral_square hC continuous_corr h1 abs_corr_le_of_far fun p hp hne => ?_
  refine (tendsto_second hp.1 hp.2 hne).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (corr_eq hm p.1 p.2).symm

private theorem integral_dens_pos : 0 < ∫ _ in arc, dens := by
  rw [setIntegral_const, smul_eq_mul]
  refine mul_pos ?_ dens_pos
  rw [arc, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private theorem total_nonpos {m : ℕ} {ε : Fin m → Bool} (h : ∀ θ, 1 ≤ ‖evalExp ε θ‖) :
    total ε ≤ 0 :=
  integral_nonpos fun θ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (phi_nonpos (h θ))

/-- Chebyshev's inequality: a bound for the proportion of the sign vectors with `total ε ≤ 0`. -/
private theorem card_nonpos_le (m : ℕ) (hA : 0 < (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε) :
    (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) / 2 ^ m ≤
      ((2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε ^ 2) /
        ((2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε) ^ 2 - 1 := by
  set A := (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε with hAdef
  set B := (2 ^ m)⁻¹ * ∑ ε : Fin m → Bool, total ε ^ 2 with hBdef
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hAs : ∑ ε : Fin m → Bool, total ε = 2 ^ m * A := by rw [hAdef]; field_simp
  have hBs : ∑ ε : Fin m → Bool, total ε ^ 2 = 2 ^ m * B := by rw [hBdef]; field_simp
  have h3 : (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) * A ^ 2 ≤
      ∑ ε : Fin m → Bool, (total ε - A) ^ 2 := by
    calc (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) * A ^ 2 =
          ∑ ε : Fin m → Bool with total ε ≤ 0, A ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ε : Fin m → Bool with total ε ≤ 0, (total ε - A) ^ 2 := by
          refine sum_le_sum fun ε hε => ?_
          have := (mem_filter.1 hε).2
          nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h4 : ∑ ε : Fin m → Bool, (total ε - A) ^ 2 = 2 ^ m * (B - A ^ 2) := by
    have : ∀ ε : Fin m → Bool, (total ε - A) ^ 2 = total ε ^ 2 - 2 * A * total ε + A ^ 2 :=
      fun ε => by ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hAs, hBs, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h4] at h3
  rw [div_le_iff₀ h2, ← sub_nonneg]
  have hA2 : 0 < A ^ 2 := by positivity
  have h5 : (B / A ^ 2 - 1) * 2 ^ m - (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) =
      (2 ^ m * (B - A ^ 2) - (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) * A ^ 2) / A ^ 2 := by
    field_simp
  rw [h5]
  exact div_nonneg (by linarith) hA2.le

/-- The proportion of the sign vectors with `total ε ≤ 0` tends to `0`. -/
private theorem tendsto_card_nonpos :
    Tendsto (fun m : ℕ => (#{ε : Fin m → Bool | total ε ≤ 0} : ℝ) / 2 ^ m) atTop (𝓝 0) := by
  have hpos := integral_dens_pos
  have h1 := tendsto_mean_total
  have h2 := (tendsto_mean_total_sq.div (h1.pow 2) (by positivity)).sub_const 1
  rw [div_self (by positivity), sub_self] at h2
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h2
  filter_upwards [h1.eventually_const_lt hpos] with m hm
  exact card_nonpos_le m hm

private theorem signPolynomialEval_exp {n : ℕ} (ε : Fin (n + 1) → Bool) (θ : ℝ) :
    signPolynomialEval ε (cexp ((θ : ℂ) * I)) = evalExp ε θ := by
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul, sgn]
  congr 1
  · split_ifs <;> simp
  · congr 1; push_cast; ring

/--
Resolved true: Kashin proved that `min_{|z| = 1} |f(z)| → 0` in probability for random `±1`
coefficients, so the proportion with `min |f| ≥ 1` tends to `0`; Konyagin sharpened this to `n ^
(-1/2 + o(1))`. Source: T. F. Bloom, Erdős Problems, Problem #525, https://www.erdosproblems.com/525
(status PROVED); resolution: B. S. Kashin, The properties of random trigonometric polynomials with
±1 coefficients, Vestnik Moskov. Univ. Ser. I Mat. Mekh. (1987), 40-46, erdosproblems.com/525: yes;
Kashin proved min |f| = o(1) in probability (Littlewood's conjecture), Konyagin min |f| ≤ n^{-1/2 +
o(1)} in probability, https://www.erdosproblems.com/525.
-/
theorem almostAllSignPolynomialsSmallOnCircle_holds :
    almostAllSignPolynomialsSmallOnCircle := by
  have h := ((tendsto_add_atTop_iff_nat 1).2 tendsto_card_nonpos).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  have hsub : {ε : Fin (n + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖} ⊆
      ↑({ε : Fin (n + 1) → Bool | total ε ≤ 0} : Finset (Fin (n + 1) → Bool)) := by
    intro ε hε
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, total_nonpos fun θ => ?_⟩
    rw [← signPolynomialEval_exp]
    exact hε _ (Complex.norm_exp_ofReal_mul_I θ)
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  calc _ ≤ (#{ε : Fin (n + 1) → Bool | total ε ≤ 0} : ℝ) / 2 ^ n := by gcongr
    _ = 2 * ((#{ε : Fin (n + 1) → Bool | total ε ≤ 0} : ℝ) / 2 ^ (n + 1)) := by
        rw [pow_succ]; field_simp

end MathlibExt.Analysis.LittlewoodPolynomialSmallValueErdosProblem525Wanted
