/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of at most three powerful numbers (Erdős Problem 941)

Erdős Problem 941: are all large integers the sum of at most three powerful numbers (i.e. if `p ∣ n`
then `p² ∣ n`)?
-/

module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.NumberTheory.KFull
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound
import MathlibExt.NumberTheory.DirichletCharacter.Jacobi
import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
import MathlibExt.NumberTheory.GeometryOfNumbers.DicksonTernary
import MathlibExt.NumberTheory.LSeries.AbelContinuation
import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import MathlibExt.NumberTheory.QuadraticForms.KroneckerFormSums
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.ThreeSquares
import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresTwelveHurwitz

@[expose] public section

namespace MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #941, https://www.erdosproblems.com/941 (status
PROVED). UnsolvedMath record UM-30007096 (`EP-941`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Powerful numbers are MathlibExt's `Nat.IsKFull 2`: positive integers `m` with `p² ∣ m` for every
prime `p ∣ m` (so `1` is powerful). 'At most three' is a list of at most three powerful summands.
formal-conjectures has no statement of this problem.
-/

/-- Erdős Problem 941: every sufficiently large integer is the sum of at most three powerful
numbers (`Nat.IsKFull 2`, MathlibExt: `m ≥ 1` with `p² ∣ m` for every prime `p ∣ m`; `1` is
powerful). -/
def sumOfAtMostThreePowerful : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ s : List ℕ, s.length ≤ 3 ∧ (∀ x ∈ s, Nat.IsKFull 2 x) ∧ s.sum = n

/-- `n` is a sum of at most three powerful numbers. -/
private def Rep (n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ 3 ∧ (∀ x ∈ s, Nat.IsKFull 2 x) ∧ s.sum = n

/-- Nonzero squares are powerful. -/
private theorem isKFull_two_sq {k : ℕ} (hk : k ≠ 0) : Nat.IsKFull 2 (k ^ 2) :=
  ⟨pow_ne_zero 2 hk, fun _p hp hpk => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpk) 2⟩

/-- Three numbers, each `0` or powerful, add up to a sum of at most three powerful numbers. -/
private theorem rep_add_add {P Q R : ℕ} (hP : P = 0 ∨ Nat.IsKFull 2 P)
    (hQ : Q = 0 ∨ Nat.IsKFull 2 Q) (hR : R = 0 ∨ Nat.IsKFull 2 R) : Rep (P + Q + R) := by
  refine ⟨[P, Q, R].filter (fun x => x ≠ 0), (List.length_filter_le _ _).trans (by simp),
    fun x hx => ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hx
    obtain ⟨hx | hx | hx, hx0⟩ := hx <;> subst hx
    · exact hP.resolve_left hx0
    · exact hQ.resolve_left hx0
    · exact hR.resolve_left hx0
  · by_cases hP0 : P = 0 <;> by_cases hQ0 : Q = 0 <;> by_cases hR0 : R = 0 <;>
      simp [List.filter, hP0, hQ0, hR0, add_assoc]

/-- A square is `0` or powerful. -/
private theorem sq_eq_zero_or_isKFull (x : ℕ) : x ^ 2 = 0 ∨ Nat.IsKFull 2 (x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · left; simp
  · exact Or.inr (isKFull_two_sq hx)

/-- Outside Legendre's exceptional set `4^a (8b + 7)`, three squares suffice. -/
private theorem rep_of_not_exceptional {n : ℕ} (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    Rep n := by
  obtain ⟨x, y, z, rfl⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n h
  exact rep_add_add (sq_eq_zero_or_isKFull x) (sq_eq_zero_or_isKFull y) (sq_eq_zero_or_isKFull z)

private lemma cube_sq {q : ℕ} (hq : 0 < q) (z : ℕ) :
    q ^ 3 * z ^ 2 = 0 ∨ Nat.IsKFull 2 (q ^ 3 * z ^ 2) := by
  by_cases hz : z = 0
  · left; simp [hz]
  right
  refine ⟨by positivity, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow _ (by decide : 2 ≤ 3))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

private theorem rep_prime_square {p m : ℕ} (hp : p.Prime) (h : Rep m) : Rep (p ^ 2 * m) := by
  obtain ⟨s, hs, hpow, rfl⟩ := h
  refine ⟨s.map (p ^ 2 * ·), by simpa, fun x hx => ?_,
    by simpa using List.sum_map_mul_left s id (p ^ 2)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact Nat.isKFull_prime_pow_mul hp le_rfl (hpow y hy)

private theorem rep_four_pow_mul {m : ℕ} (h : Rep m) (a : ℕ) : Rep (4 ^ a * m) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ, mul_comm (4 ^ a) 4, mul_assoc]; exact rep_prime_square Nat.prime_two ih

/-- `4 (8b + 7)` is two squares plus `8 z²`, by Dickson's `(1,1,2)` theorem. -/
private theorem rep_four_mul_eight_mul_add_seven (b : ℕ) : Rep (4 * (8 * b + 7)) := by
  obtain ⟨x, y, z, h⟩ := (Nat.dickson_one_one_two (8 * b + 7)).mpr (by
    rintro ⟨c, d, h⟩
    have : 2 ∣ 8 * b + 7 := ⟨4 ^ c * (8 * d + 7), by rw [h]; ring⟩
    omega)
  have hN : x.natAbs ^ 2 + y.natAbs ^ 2 + 2 * z.natAbs ^ 2 = 8 * b + 7 := by
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + 2 * z.natAbs ^ 2 : ℕ) : ℤ) = ((8 * b + 7 : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
      exact_mod_cast h
    exact_mod_cast this
  have e : 4 * (8 * b + 7) = (2 * x.natAbs) ^ 2 + (2 * y.natAbs) ^ 2 + 8 * z.natAbs ^ 2 := by
    rw [← hN]; ring
  rw [e]
  exact rep_add_add (sq_eq_zero_or_isKFull _) (sq_eq_zero_or_isKFull _)
    (cube_sq (q := 2) (by decide) _)

-- The lower bound for quadratic L-values at 1 is Siegel's theorem. See C. L. Siegel,
-- *Über die Classenzahl quadratischer Zahlkörper*, Acta Arith. 1 (1935),
-- 83–86 (not read; unverified).
-- For the two Dirichlet series used here, P is the entire function obtained on multiplying
-- by s − 1. The residue is P(1).
namespace SiegelBound
noncomputable section

open Filter Topology Complex DirichletCharacter
open scoped ComplexOrder

-- Coefficients about 2, in the variable 2 − s. With this sign convention a Dirichlet
-- series with nonnegative coefficients has nonnegative Taylor coefficients.
private def coeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * iteratedDeriv k g 2 / (k.factorial : ℂ)

private lemma pole_deriv (k : ℕ) {z : ℂ} (hz : z ≠ 1) :
    iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) z =
    (-1 : ℂ) ^ k * k.factorial * ((z - 1)⁻¹) ^ (k + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) =ᶠ[𝓝 z]
        fun w => (-1 : ℂ) ^ k * k.factorial * ((w - 1)⁻¹) ^ (k + 1) := by
      filter_upwards [eventually_ne_nhds hz] with w hw using ih hw
    have hd := (((hasDerivAt_id' z).sub_const 1).inv (sub_ne_zero.mpr hz)).pow (k + 1)
    rw [he.deriv_eq]
    refine (hd.const_mul ((-1 : ℂ) ^ k * k.factorial)).deriv.trans ?_
    simp only [Pi.inv_apply]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv, ← inv_pow]
    ring

private lemma pole_coeff (P : ℂ → ℂ) (hd : Differentiable ℂ P) (k : ℕ) :
    coeff (fun s => P s / (s - 1)) k = coeff (dslope P 1) k + P 1 := by
  have he : (fun s => P s / (s - 1)) =ᶠ[𝓝 (2 : ℂ)]
      dslope P 1 + (fun s => P 1 * (s - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 1)] with s hs
    simp only [Pi.add_apply, dslope_of_ne P hs, slope_def_field, div_eq_mul_inv]; ring
  have hg : Differentiable ℂ (dslope P 1) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
  have hi : AnalyticAt ℂ (fun s : ℂ => P 1 * (s - 1)⁻¹) 2 :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num))
  unfold coeff
  rw [he.iteratedDeriv_eq k, iteratedDeriv_add hg.contDiff.contDiffAt hi.contDiffAt,
    iteratedDeriv_const_mul_field, pole_deriv k (by norm_num : (2 : ℂ) ≠ 1)]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hm : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  norm_num
  field_simp
  linear_combination P 1 * k.factorial * hm

private lemma coeff_hasSum {g : ℂ → ℂ} (hd : Differentiable ℂ g) (r : ℝ) :
    HasSum (fun k => (coeff g k).re * r ^ k) (g (2 - r)).re := by
  refine (Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hd 2 (2 - r))).congr_fun ?_
  intro k
  rw [show (coeff g k).re * r ^ k = (coeff g k * (↑(r ^ k) : ℂ)).re by
      simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero],
    Complex.ofReal_pow]
  congr 1
  rw [show (2 - r - 2 : ℂ) = -1 * r by ring, mul_pow, smul_eq_mul, smul_eq_mul, coeff]
  ring

private lemma coeff_norm {g : ℂ → ℂ} (hd : Differentiable ℂ g) {M : ℝ}
    (hb : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g z‖ ≤ M) (k : ℕ) :
    ‖coeff g k‖ ≤ M * ((2 : ℝ) / 3) ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    hd.diffContOnCl hb
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [coeff, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
  apply (div_le_iff₀ hk).mpr
  convert h using 1
  rw [div_eq_mul_inv ((k.factorial : ℝ) * M), ← inv_pow,
    show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num]; ring

private lemma interp (x R M t : ℝ) (ht : 0 < t) (ht' : t < 1) (hx : x ≤ R) (hy : x ≤ M)
    (hR : 0 ≤ R) (hM : 0 ≤ M) : x ≤ R ^ (1 - t) * M ^ t := by
  by_cases h : x ≤ 0
  · exact h.trans (by positivity)
  have hpos := lt_of_not_ge h
  calc
    x = x ^ (1 - t) * x ^ t := by rw [← Real.rpow_add hpos]; simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hpos.le hx (by linarith))
      (Real.rpow_le_rpow hpos.le hy ht.le) (by positivity) (by positivity)

-- After removing the pole, a coefficient can be negative. Its negative part is bounded
-- both by the residue R and by the Cauchy estimate M(2/3)^k. Interpolate and sum.
private lemma coeff_sum_bound {g : ℂ → ℂ} (hd : Differentiable ℂ g) {M R t r : ℝ}
    (hb : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g z‖ ≤ M)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hRM : R ≤ M) (ht : 0 < t) (ht' : t < 1) (hr : 1 < r)
    (hrt : (2 / 3 : ℝ) ^ t * r < 1)
    (h0 : 1 ≤ (coeff g 0).re + R) (hpos : ∀ k, -(coeff g k).re ≤ R) :
    1 ≤ (g (2 - r)).re + R ^ (1 - t) * M ^ t * (1 - (2 / 3 : ℝ) ^ t * r)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have h0' : 1 ≤ (coeff g 0).re + R ^ (1 - t) * M ^ t := by
    linarith [interp R R M t ht ht' le_rfl hRM hR hM]
  have H := (hasSum_geometric_of_lt_one (by positivity) hrt).mul_left (R ^ (1 - t) * M ^ t)
  have HS := (coeff_hasSum hd r).add H
  apply h0'.trans
  have hn : ∀ k, 0 ≤ (coeff g k).re * r ^ k + R ^ (1 - t) * M ^ t * ((2 / 3 : ℝ) ^ t * r) ^ k := by
    intro k
    have h := interp (-(coeff g k).re) R (M * ((2 : ℝ) / 3) ^ k) t ht ht' (hpos k)
      ((neg_le_abs _).trans ((abs_re_le_norm _).trans (coeff_norm hd hb k))) hR (by positivity)
    rw [Real.mul_rpow hM (by positivity), ← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (by norm_num)] at h
    rw [mul_pow, ← mul_assoc, ← add_mul]
    exact mul_nonneg (by linarith) (by positivity)
  simpa using HS.summable.le_tsum 0 (fun k _ => hn k) |>.trans_eq HS.tsum_eq

private def Regular (P : ℂ → ℂ) : Prop :=
  Differentiable ℂ P ∧ 1 ≤ (P 2).re ∧ ∀ k, 0 ≤ (coeff (fun s => P s / (s - 1)) k).re

private lemma bound_regular {P : ℂ → ℂ} (hP : Regular P) {B t r : ℝ}
    (hb : ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖P z‖ ≤ B)
    (ht : 0 < t) (ht' : t < 1) (hr : 1 < r) (hrt : (2 / 3 : ℝ) ^ t * r < 1)
    (hs : 0 ≤ (P (2 - r)).re) :
    1 ≤ ‖P 1‖ ^ (1 - t) * (4 * B) ^ t * ((r - 1)⁻¹ + (1 - (2 / 3 : ℝ) ^ t * r)⁻¹) := by
  have hR := hb 1 (by rw [mem_closedBall_iff_norm]; norm_num)
  have hB := (norm_nonneg _).trans hR
  have hRB : ‖P 1‖ ≤ 4 * B := by linarith
  let g := dslope P 1
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hP.1.differentiableOn)
  have hbg : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g z‖ ≤ 4 * B := by
    intro z hz
    have hbz := hb z (Metric.sphere_subset_closedBall hz)
    have hz' := mem_sphere_iff_norm.mp hz
    have hz1 : 1 / 2 ≤ ‖z - 1‖ := by
      have h := norm_sub_le (z - 1) (2 - 1 : ℂ)
      rw [sub_sub_sub_cancel_right, hz'] at h
      norm_num at h
      linarith
    have hne : z ≠ 1 := by intro h; norm_num [h] at hz1
    unfold g
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖z - 1‖)).mpr
    nlinarith [norm_sub_le (P z) (P 1)]
  have h0 : 1 ≤ (coeff g 0).re + ‖P 1‖ := by
    have h := pole_coeff P hP.1 0
    change _ = coeff g 0 + P 1 at h
    have h' : 1 ≤ (coeff (fun s => P s / (s - 1)) 0).re := by
      norm_num [coeff]; exact hP.2.1
    rw [h, add_re] at h'
    linarith [re_le_norm (P 1)]
  have hpos (k) : -(coeff g k).re ≤ ‖P 1‖ := by
    have h := hP.2.2 k
    rw [pole_coeff P hP.1, add_re] at h
    change 0 ≤ (coeff g k).re + (P 1).re at h
    linarith [re_le_norm (P 1)]
  have hsum := coeff_sum_bound hg hbg (by positivity) (norm_nonneg _) hRB ht ht' hr hrt h0 hpos
  rw [mul_add]
  apply hsum.trans
  apply add_le_add_left
  have hx : (2 - r : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this; linarith
  have he : (2 - (r : ℂ) - 1) = ↑(-(r - 1)) := by push_cast; ring
  change (dslope P 1 _).re ≤ _
  rw [dslope_of_ne _ hx, slope_def_field, he, div_eq_mul_inv, ← Complex.ofReal_inv,
    mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, inv_neg, mul_neg, ← neg_mul]
  apply mul_le_mul_of_nonneg_right _ (by exact inv_nonneg.mpr (by linarith))
  exact le_trans (by linarith [re_le_norm (P 1)] : _ ≤ ‖P 1‖)
    (interp _ _ _ _ ht ht' le_rfl hRB (norm_nonneg _) (by positivity))

private lemma lower_of_interp {ε t C : ℝ} (ht' : t < 1)
    (he : ε * (1 - t) = 3 * t) (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∀ R q : ℝ, 0 ≤ R → 0 < q →
      1 ≤ R ^ (1 - t) * q ^ (3 * t) * C → c * q ^ (-ε) ≤ R := by
  refine ⟨C⁻¹ ^ ((1 - t)⁻¹), by positivity, fun R q hR hq h => ?_⟩
  have hu : 0 < 1 - t := by linarith
  have h1 : C⁻¹ ≤ (R * q ^ ε) ^ (1 - t) := by
    rw [Real.mul_rpow hR (by positivity), ← Real.rpow_mul hq.le, he]
    rw [inv_le_iff_one_le_mul₀ hC]; exact h
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (1 - t)⁻¹)
  rw [Real.rpow_rpow_inv (by positivity) hu.ne'] at h2
  rw [Real.rpow_neg hq.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h2

-- A point just left of the pole where Re P is nonnegative gives a lower bound on the
-- residue, provided P has a polynomial bound in q on the closed disc.
private theorem landau (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ b < 2 ∧ ∀ r : ℝ, 1 < r → r ≤ b → ∀ A > (0 : ℝ),
      ∃ c > (0 : ℝ), ∀ (P : ℂ → ℂ) (q : ℝ), 0 < q → Regular P →
        (∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖P z‖ ≤ A * q ^ 3) →
        0 ≤ (P (2 - r)).re → c * q ^ (-ε) ≤ ‖P 1‖ := by
  let t := ε / (3 + ε)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : ε * (1 - t) = 3 * t := by unfold t; field_simp; ring
  have hu : (2 / 3 : ℝ) ^ t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
  have hu0 : 0 < (2 / 3 : ℝ) ^ t := by positivity
  obtain ⟨b, hb, hb'⟩ := exists_between (show 1 < min (2 : ℝ) ((2 / 3 : ℝ) ^ t)⁻¹ from
    lt_min (by norm_num) ((one_lt_inv₀ hu0).mpr hu))
  refine ⟨b, hb, (lt_min_iff.mp hb').1, fun r hr hr' A hA => ?_⟩
  have hrt : (2 / 3 : ℝ) ^ t * r < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hu0, one_div]; exact hr'.trans_lt (lt_min_iff.mp hb').2
  let D := (r - 1)⁻¹ + (1 - (2 / 3 : ℝ) ^ t * r)⁻¹
  have hD : 0 < D := add_pos (inv_pos.mpr (sub_pos.mpr hr)) (inv_pos.mpr (sub_pos.mpr hrt))
  obtain ⟨c, hc, H⟩ := lower_of_interp ht' he (by positivity : 0 < (4 * A) ^ t * D)
  refine ⟨c, hc, fun P q hq hP hbP hs => H _ _ (norm_nonneg _) hq ?_⟩
  have h := bound_regular hP hbP ht ht' hr hrt hs
  rw [← mul_assoc 4, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hq.le] at h
  push_cast at h
  convert h using 1
  unfold D; ring

open MeasureTheory Finset
variable {q d : ℕ} [NeZero q] [NeZero d]

private lemma partial_bound {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖abelPartialSum (fun k => χ k) n‖ ≤ (q : ℝ) ∧
    ‖abelPartialSum (fun k => χ k) n‖ ≤ (n : ℝ) := by
  have he : abelPartialSum (fun k => χ k) n = χ.partialSum n := by
    induction n with
    | zero => simp [abelPartialSum]
    | succ n ih =>
      have h := χ.partialSum_sub hχ ((n + 1 : ℕ) : ZMod q)
      rw [Nat.cast_succ, add_sub_cancel_right] at h
      unfold abelPartialSum at *
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.cast_succ]; linear_combination -h
  rw [he, DirichletCharacter.partialSum]
  have h : ‖∑ k ∈ range (n : ZMod q).val, χ (k + 1)‖ ≤ ((n : ZMod q).val : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := range (n : ZMod q).val)
      (fun k _ => χ.norm_le_one ((k : ZMod q) + 1))
  rw [ZMod.val_natCast] at h ⊢
  exact ⟨h.trans (by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le),
    h.trans (by exact_mod_cast Nat.mod_le n q)⟩

private lemma abel_bigO {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    (fun n => abelPartialSum (fun k => χ k) n) =O[atTop] fun n => (n : ℝ) ^ (0 : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨q, Eventually.of_forall fun n => ?_⟩
  simpa using (partial_bound hχ n).1

private lemma abel_eq {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = abelContinuation (fun k => χ k) s := by
  have hd : DifferentiableOn ℂ (abelContinuation (fun k => χ k)) {z : ℂ | 0 < z.re} :=
    fun _ hz => (differentiableAt_abelContinuation _ hz (abel_bigO hχ)).differentiableWithinAt
  have he : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] abelContinuation (fun k => χ k) := by
    filter_upwards [continuous_re.continuousAt (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))]
      with z hz
    have hz' : 1 < z.re := hz
    rw [χ.LFunction_eq_LSeries hz', abelContinuation_eq_LSeries _ le_rfl (by linarith : 0 < z.re)
      (ZMod.LSeriesSummable_of_one_lt_re χ hz') (abel_bigO hχ)]
  exact ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd
    (isOpen_lt continuous_const continuous_re)).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd (isOpen_lt continuous_const continuous_re))
      (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) he hs

-- Interpolate the trivial partial-sum bound with the bound by a full period.
private lemma norm_L_bound {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 1 - t < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * ((q : ℝ) ^ t / (s.re + t - 1)) := by
  rw [abel_eq hχ (by linarith : 0 < s.re), abelContinuation, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hr : -s.re - t < -1 := by linarith
  have h : Integrable (fun x : ℝ => (q : ℝ) ^ t * x ^ (-s.re - t))
      (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt hr zero_lt_one).const_mul _
  refine (norm_integral_le_of_norm_le h ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have ha := partial_bound hχ ⌊x⌋₊
    have hA : ‖abelSummatory (fun k => χ k) x‖ ≤ x ^ (1 - t) * (q : ℝ) ^ t := by
      rcases ht'.eq_or_lt with h1 | h1
      · simpa [h1, abelSummatory] using ha.1
      exact interp _ x q t ht h1 (ha.2.trans (Nat.floor_le hx0.le)) ha.1 hx0.le (by positivity)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, neg_re, add_re, one_re]
    apply (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ x ^ (-(s.re + 1)))).trans
    rw [mul_comm (x ^ (1 - t)), mul_assoc, ← Real.rpow_add hx0]
    exact le_of_eq (by congr 2; ring)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hr zero_lt_one, Real.one_rpow]
    rw [show -s.re - t + 1 = -(s.re + t - 1) by ring, neg_div_neg_eq, mul_one_div]

private lemma norm_L_disk {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (2 : ℂ) (3 / 2)) : ‖χ.LFunction z‖ ≤ 8 * q := by
  rw [mem_closedBall_iff_norm] at hz
  have hzr : 1 / 2 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - 2)).trans hz
    norm_num at h
    linarith [(abs_le.mp h).1]
  have hz' : ‖z‖ ≤ 4 := by
    have h := norm_sub_norm_le z 2
    rw [Complex.norm_ofNat] at h; linarith
  have h := norm_L_bound hχ zero_lt_one le_rfl (by linarith : (1 : ℝ) - 1 < z.re)
  rw [Real.rpow_one, add_sub_cancel_right, ← mul_div_assoc] at h
  apply h.trans
  rw [div_le_iff₀ (by linarith : 0 < z.re)]
  nlinarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_right hzr (Nat.cast_nonneg (α := ℝ) q)]

private lemma L_real {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1)
    {x : ℝ} (hx : 0 < x) : (χ.LFunction x).im = 0 := by
  rw [abel_eq hχ (show 0 < (x : ℂ).re from hx)]
  have h := continuous_im.continuousAt.tendsto.comp
    (tendsto_abelContinuation_Icc _ (show 0 < (x : ℂ).re from hx) (abel_bigO hχ))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
  simp only [Function.comp_apply, im_sum]
  symm
  apply sum_eq_zero
  intro j hj
  rw [LSeries.term_of_ne_zero (by have := (mem_Icc.mp hj).1; omega : j ≠ 0),
    ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg j)]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr h2 j with hj | hj | hj <;> simp [hj]

open _root_.ArithmeticFunction

private abbrev af {N : ℕ} (χ : DirichletCharacter ℂ N) := toArithmeticFunction (fun n : ℕ => χ n)

private def mix (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ (q * d) :=
  changeLevel (dvd_mul_right q d) χ * changeLevel (dvd_mul_left d q) ψ

omit [NeZero q] [NeZero d] in
private lemma mix_sq {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ d}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) : mix χ ψ ^ 2 = 1 := by
  rw [mix, mul_pow, ← map_pow, ← map_pow, hχ, hψ, map_one, map_one, one_mul]

private lemma mix_eval (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d) (m : ℕ) :
    mix χ ψ m = χ m * ψ m := by
  rw [mix, MulChar.mul_apply]
  by_cases h : IsUnit (m : ZMod (q * d))
  · have H {N : ℕ} [NeZero N] (e : N ∣ q * d) (τ : DirichletCharacter ℂ N) :
        changeLevel e τ m = τ m := by
      rw [← h.unit_spec, changeLevel_eq_cast_of_dvd, h.unit_spec, ZMod.cast_natCast e]
    rw [H, H]
  · rw [MulChar.map_nonunit _ h, zero_mul]
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right, not_and_or] at h
    rcases h with h | h
    · rw [MulChar.map_nonunit χ (show ¬ IsUnit (m : ZMod q) by rwa [ZMod.isUnit_iff_coprime]),
      zero_mul]
    · rw [MulChar.map_nonunit ψ (show ¬ IsUnit (m : ZMod d) by rwa [ZMod.isUnit_iff_coprime]),
      mul_zero]

omit [NeZero q] [NeZero d] in
private lemma twist {N : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d)
    (η : DirichletCharacter ℂ N) (he : ∀ m : ℕ, η m = χ m * ψ m) (n : ℕ) :
    (af η * af ψ) n = ψ n * χ.zetaMul n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => af η i * af ψ j),
    zetaMul, coe_zeta_mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.mem_divisors.mp hi
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  have hn := Nat.div_mul_cancel h.1
  have hj : n / i ≠ 0 := fun hh => h.2 (by simpa [hh] using hn.symm)
  rw [← η.apply_eq_toArithmeticFunction_apply hi0, ← ψ.apply_eq_toArithmeticFunction_apply hj,
    ← χ.apply_eq_toArithmeticFunction_apply hi0, he, mul_assoc, ← map_mul, ← Nat.cast_mul,
    mul_comm i, hn, mul_comm]

omit [NeZero q] [NeZero d] in
private lemma twist_nonneg {N : ℕ} {χ : DirichletCharacter ℂ q} (ψ : DirichletCharacter ℂ d)
    (η : DirichletCharacter ℂ N) (he : ∀ m : ℕ, η m = χ m * ψ m) {p : ℕ} (hp : p.Prime)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hs : 0 ≤ ψ p ∨ χ p = -1) (k : ℕ) :
    0 ≤ (χ.zetaMul * (af η * af ψ)) (p ^ k) := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_nonneg
  intro v hv
  have h := Nat.mem_divisorsAntidiagonal.mp hv
  have hv2 : v.2 ∣ p ^ k := ⟨v.1, (mul_comm _ _).trans h.1 |>.symm⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hv2
  apply mul_nonneg (zetaMul_nonneg hχ _)
  rw [hj, twist χ ψ η he, Nat.cast_pow, map_pow]
  by_cases hps : 0 ≤ ψ p
  · exact mul_nonneg (pow_nonneg hps j) (zetaMul_nonneg hχ _)
  have hne : ψ p = -1 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ p with h | h | h
    · exact (hps (le_of_eq h.symm)).elim
    · exact (hps (h.symm ▸ zero_le_one)).elim
    · exact h
  rw [hne]
  rcases Nat.even_or_odd j with hj' | hj'
  · rw [hj'.neg_one_pow, one_mul]; exact zetaMul_nonneg hχ _
  · have hzero : χ.zetaMul (p ^ j) = 0 := by
      rw [zetaMul, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      simp only [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp.ne_zero),
        Nat.cast_pow, map_pow, hs.resolve_left hps, neg_one_geom_sum]
      rw [ite_eq_left (show _root_.Even (j + 1) from hj'.add_odd (by decide))]
    rw [hzero, mul_zero]

-- At each prime power we may interchange χ and ψ before pairing the four factors.
private lemma four_nonneg {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ d}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ (χ.zetaMul * (af (mix χ ψ) * af ψ)) n := by
  have hm := χ.isMultiplicative_zetaMul.mul ((mix χ ψ).isMultiplicative_toArithmeticFunction.mul
    ψ.isMultiplicative_toArithmeticFunction)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [hm.multiplicative_factorization _ hn]
  apply prod_nonneg
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  by_cases h : 0 ≤ ψ p ∨ χ p = -1
  · exact twist_nonneg ψ _ (mix_eval χ ψ) hp' hχ hψ h _
  have hc : 0 ≤ χ p := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h' | h' | h'
    · rw [h']
    · rw [h']; exact zero_le_one
    · exact (h (.inr h')).elim
  have he : χ.zetaMul * (af (mix χ ψ) * af ψ) = ψ.zetaMul * (af (mix χ ψ) * af χ) := by
    unfold zetaMul af; ac_rfl
  change 0 ≤ (χ.zetaMul * (af (mix χ ψ) * af ψ)) _
  rw [he]
  exact twist_nonneg χ _ (fun m => (mix_eval χ ψ m).trans (mul_comm _ _)) hp' hψ hχ (.inl hc) _

private lemma regL {P : ℂ → ℂ} (hd : Differentiable ℂ P) (f : ArithmeticFunction ℂ)
    (h1 : f 1 = 1) (hpos : ∀ n, 0 ≤ f n)
    (hf : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable f s)
    (he : ∀ {s : ℂ}, 1 < s.re → P s / (s - 1) = LSeries f s) : Regular P := by
  have ha : LSeries.abscissaOfAbsConv f ≤ ↑(1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ h => hf h)
  have h2 : 1 < (2 : ℂ).re := by norm_num
  refine ⟨hd, ?_, fun k => ?_⟩
  · have hx := he h2
    norm_num at hx
    rw [hx]
    have hsum : Summable (LSeries.term f (2 : ℂ)) := hf h2
    have hp (n : ℕ) : 0 ≤ LSeries.term f 2 n := by
      simpa using LSeries.term_nonneg (a := f) (hpos n) 2
    have h := hsum.le_tsum 1 (fun n _ => hp n)
    rw [LSeries.term_of_ne_zero one_ne_zero, h1, Nat.cast_one, one_cpow, div_one] at h
    exact (Complex.le_def.mp h).1
  · have heq : (fun s => P s / (s - 1)) =ᶠ[𝓝 (2 : ℂ)] LSeries f := by
      filter_upwards [continuous_re.continuousAt (lt_mem_nhds h2)] with z hz using he hz
    have h1' : LSeries.abscissaOfAbsConv f < ↑(2 : ℝ) :=
      ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
    have h : 0 ≤ (-1 : ℂ) ^ k * iteratedDeriv k (LSeries f) 2 := by
      simpa using LSeries.iteratedDeriv_alternating (a := f) hpos h1' k
    rw [coeff, heq.iteratedDeriv_eq k, Complex.div_natCast_re]
    exact div_nonneg (Complex.nonneg_iff.mp h).1 (by positivity)

private def P₂ (χ : DirichletCharacter ℂ q) (s : ℂ) := LFunctionTrivChar₁ 1 s * χ.LFunction s

private def P₄ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d) (s : ℂ) :=
  P₂ χ s * ((mix χ ψ).LFunction s * ψ.LFunction s)

private lemma P₂_one (χ : DirichletCharacter ℂ q) : P₂ χ 1 = χ.LFunction 1 := by
  simp [P₂, LFunctionTrivChar₁]

omit [NeZero q] in
private lemma af_sum (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (af χ) s :=
  (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

private lemma afL (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (af χ) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]; exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply _).symm

private lemma P₂_eq (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    P₂ χ s / (s - 1) = LSeries χ.zetaMul s := by
  have h1 : s ≠ 1 := fun h => by simp [h] at hs
  rw [P₂, LFunctionTrivChar₁, Function.update_of_ne h1, LFunctionTrivChar,
    LFunction_modOne_eq, zetaMul, ← ArithmeticFunction.coe_mul,
      LSeries_convolution' _ (af_sum χ hs)]
  · have he : LSeries (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) s = riemannZeta s := by
      rw [← LSeries_zeta_eq_riemannZeta hs]
      exact LSeries_congr (fun _ => natCoe_apply) s
    rw [he, afL χ hs]
    field_simp
  · exact (LSeriesSummable_congr _ (fun _ => natCoe_apply)).2 (LSeriesSummable_zeta_iff.mpr hs)

private lemma reg_two {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) :
    Regular (P₂ χ) :=
  regL ((differentiable_LFunctionTrivChar₁ 1).mul (differentiable_LFunction hχ)) _
    χ.isMultiplicative_zetaMul.map_one (zetaMul_nonneg h2)
    (fun h => χ.LSeriesSummable_zetaMul h) (fun h => P₂_eq χ h)

private lemma reg_four {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) (hψ : ψ ≠ 1) (h3 : ψ ^ 2 = 1) (hm : mix χ ψ ≠ 1) :
    Regular (P₄ χ ψ) := by
  have ha := χ.isMultiplicative_zetaMul.mul ((mix χ ψ).isMultiplicative_toArithmeticFunction.mul
    ψ.isMultiplicative_toArithmeticFunction)
  apply regL (P := P₄ χ ψ) ((reg_two hχ h2).1.mul ((differentiable_LFunction hm).mul
    (differentiable_LFunction hψ))) _ ha.map_one (four_nonneg h2 h3)
  · exact fun hs => LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
      (LSeriesSummable_mul (af_sum _ hs) (af_sum _ hs))
  · intro s hs
    rw [P₄, mul_div_right_comm, P₂_eq χ hs, ← ArithmeticFunction.coe_mul, LSeries_convolution'
      (χ.LSeriesSummable_zetaMul hs) (LSeriesSummable_mul (af_sum _ hs) (af_sum _ hs)),
      ← ArithmeticFunction.coe_mul, LSeries_convolution' (af_sum _ hs) (af_sum _ hs),
        afL _ hs, afL _ hs]

private lemma L_one_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) :
    0 < (χ.LFunction 1).re := by
  have hc :=
    (continuous_re.comp ((reg_two hχ h2).1.continuous.comp continuous_ofReal)).continuousAt
      (x := (1 : ℝ))
  have h0 : 0 ≤ (P₂ χ (↑(1 : ℝ))).re := by
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    change 0 ≤ (P₂ χ x).re
    have h := P₂_eq χ (s := x) hx
    have hp : 0 ≤ LSeries χ.zetaMul x := tsum_nonneg fun n =>
      LSeries.term_nonneg (a := χ.zetaMul) (zetaMul_nonneg h2 n) _
    rw [div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast hx.ne' : (x : ℂ) ≠ 1))] at h
    rw [h, mul_re, sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_zero,
      mul_zero, sub_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp hp).1 (sub_nonneg.mpr hx.le)
  rw [ofReal_one, P₂_one] at h0
  exact h0.lt_of_ne fun h => LFunction_apply_one_ne_zero hχ (Complex.ext h.symm
    (by simpa using L_real hχ h2 zero_lt_one))

private lemma four_omega (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, n ≠ 0 → (4 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    |>.eventually (eventually_ge_atTop 4))
  refine ⟨4 ^ N, by positivity, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => N ≤ p)
  have h0 : S ⊆ n.primeFactors := filter_subset _ _
  have hcard : n.primeFactors.card ≤ N + S.card := by
    have hsub : n.primeFactors ⊆ range N ∪ S := by
      intro p hp
      simp only [mem_union, mem_range, S, mem_filter, hp, true_and]; omega
    exact (card_le_card hsub).trans (by simpa using card_union_le (range N) S)
  have hs : (4 : ℝ) ^ S.card ≤ ((∏ p ∈ S, p : ℕ) : ℝ) ^ ε := by
    have haux (U : Finset ℕ) (hu : U ⊆ S) : (4 : ℝ) ^ U.card ≤ ((∏ p ∈ U, p : ℕ) : ℝ) ^ ε := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [card_insert_of_notMem ha, prod_insert ha, Nat.cast_mul,
          Real.mul_rpow (by positivity) (by positivity), pow_succ']
        exact mul_le_mul (hN a (mem_filter.mp (hu (mem_insert_self a U))).2)
          (ih (Subset.trans (subset_insert _ _) hu)) (by positivity) (by positivity)
    exact haux S (Subset.refl _)
  have hd : (∏ p ∈ S, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ h0).trans (Nat.prod_primeFactors_dvd _)
  have hle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  calc
    _ ≤ (4 : ℝ) ^ (N + S.card) := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ _ := by rw [pow_add]; gcongr; exact hs.trans (Real.rpow_le_rpow (by positivity) hle hε.le)

private lemma change_bounds {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hd : q ∣ d) :
    ‖χ.LFunction 1‖ * ((2 : ℝ) ^ d.primeFactors.card)⁻¹ ≤ ‖(changeLevel hd χ).LFunction 1‖ ∧
    ‖(changeLevel hd χ).LFunction 1‖ ≤ ‖χ.LFunction 1‖ * 2 ^ d.primeFactors.card := by
  rw [LFunction_changeLevel hd χ (.inl hχ), norm_mul, norm_prod]
  have h (p : ℕ) (hp : p ∈ d.primeFactors) :
      (2 : ℝ)⁻¹ ≤ ‖(1 : ℂ) - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ ∧
        ‖(1 : ℂ) - χ p * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 2 := by
    have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [cpow_neg, cpow_one]
    have hb : ‖χ p * (p : ℂ)⁻¹‖ ≤ (2 : ℝ)⁻¹ := by
      rw [norm_mul, norm_inv, norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
        (by simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hp2)
    have h1 := norm_sub_norm_le (1 : ℂ) (χ p * (p : ℂ)⁻¹)
    have h2 := norm_sub_le (1 : ℂ) (χ p * (p : ℂ)⁻¹)
    rw [norm_one] at h1 h2
    constructor <;> linarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← inv_pow, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => (h p hp).1)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => (h p hp).2)

private lemma same_character {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1) (h2 : ψ ^ 2 = 1)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h : mix χ ψ = 1) :
    ‖ψ.LFunction 1‖ ≤ ‖χ.LFunction 1‖ * 4 ^ (q * d).primeFactors.card := by
  have he : changeLevel (dvd_mul_right q d) χ = changeLevel (dvd_mul_left d q) ψ := by
    have h3 : changeLevel (dvd_mul_left d q) ψ ^ 2 = 1 := by rw [← map_pow, h2, map_one]
    rw [mix] at h
    exact mul_right_cancel (h.trans (by rw [← sq, h3]))
  have hb := (change_bounds hψ (dvd_mul_left d q)).1
  rw [← he] at hb
  have hm := hb.trans (change_bounds hχ (dvd_mul_right q d)).2
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow] at hm
  norm_num at hm
  exact hm

private lemma P_bounds : ∃ A > (0 : ℝ),
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖P₂ χ z‖ ≤ A * (q : ℝ) ^ 3) ∧
    ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ ≠ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → mix χ ψ ≠ 1 →
      ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2), ‖P₄ χ ψ z‖ ≤ A * (8 * d : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    (differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn
  let A := (|B|+1) * 8
  have H (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
      (z : ℂ) (hz : z ∈ Metric.closedBall (2 : ℂ) (3 / 2)) : ‖P₂ χ z‖ ≤ A * q := by
    rw [P₂, norm_mul, show A * q = (|B| + 1) * (8 * q) by unfold A; ring]
    gcongr
    · linarith [hB z hz, le_abs_self B]
    · exact norm_L_disk hχ hz
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_, ?_⟩
  · intro q _ χ hχ z hz
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    exact (H q χ hχ z hz).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hq (by decide : (3 : ℕ) ≠ 0)) hA.le)
  · intro d _ ψ hψ q _ χ hχ hm z hz
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have h2 := mul_le_mul (norm_L_disk hm hz) (norm_L_disk hψ hz) (norm_nonneg _)
      (by positivity)
    have h3 := mul_le_mul (H q χ hχ z hz) h2 (by positivity) (by positivity)
    rw [P₄, norm_mul, norm_mul]
    apply h3.trans
    push_cast
    convert mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide : (2 : ℕ) ≤ 3))
      (by positivity : 0 ≤ A * (8 * d : ℝ) ^ 2) using 1
    ring

private lemma divide_bound {ε c A R n : ℝ} (hn : 0 < n) (hA : 0 < A)
    (h : c * n ^ (-ε) ≤ R * (A * n ^ ε)) : c / A * n ^ (-(ε + ε)) ≤ R := by
  rw [neg_add, Real.rpow_add hn, Real.rpow_neg hn.le]
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < A * n ^ ε * n ^ ε)).mp
  convert h using 1
  · field_simp
  · ring

-- Either the two-factor products all have the required sign at 2 − b, or fix a ψ
-- for which the real part changes sign. A zero of that real part supplies a common point
-- for the four-factor products. The same-character case needs only change of level.
private theorem siegel_small (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      c * (q : ℝ) ^ (-(ε + ε)) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨A, hA, HA, HB⟩ := P_bounds
  obtain ⟨b, hb, hb', H⟩ := landau ε hε
  by_cases h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      0 ≤ (P₂ χ (2 - b)).re
  · obtain ⟨c, hc, Hc⟩ := H b hb le_rfl A hA
    refine ⟨c, hc, fun q _ χ hχ h2 => ?_⟩
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have hc' := Hc _ q (by positivity) (reg_two hχ h2) (HA _ χ hχ) (h _ χ hχ h2)
    rw [P₂_one] at hc'
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hc.le) hc'
  push Not at h
  obtain ⟨d, hd, ψ, hψ, h3, hneg⟩ := h
  let f (x : ℝ) := (P₂ ψ (2 - x)).re
  have hf : Continuous f := continuous_re.comp ((reg_two hψ h3).1.continuous.comp
    (continuous_const.sub continuous_ofReal))
  have h1 : 0 < f 1 := by norm_num [f, P₂_one]; exact L_one_pos hψ h3
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hb.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f b) (f 1) from ⟨hneg.le, h1.le⟩)
  have hr1 : 1 < r := hr.1.lt_of_ne (by rintro rfl; exact h1.ne' hr0)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨c, hc, Hc⟩ := H r hr1 hr.2 (A * (8 * d : ℝ) ^ 2) (by positivity)
  obtain ⟨C, hC, HC⟩ := four_omega ε hε
  let K := (d : ℝ) ^ ε / ε * ‖ψ.LFunction 1‖
  have hψ1 := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (c / K) (‖ψ.LFunction 1‖ / (C * (d : ℝ) ^ ε)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro q _ χ hχ h2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq0 : (0 : ℝ) < q := by positivity
  by_cases hm : mix χ ψ = 1
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    apply divide_bound hq0 (by positivity)
    have h0 := same_character hψ h3 hχ hm
    have h5 := HC (q * d) (NeZero.ne _)
    rw [Nat.cast_mul, Real.mul_rpow hq0.le hd'.le] at h5
    calc
      _ ≤ ‖ψ.LFunction 1‖ := mul_le_of_le_one_right hψ1.le
        (Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith))
      _ ≤ _ := h0.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  apply divide_bound hq0 hK
  have hs : 0 ≤ (P₄ χ ψ (2 - r)).re := by
    have hx : 0 < 2 - r := sub_pos.mpr (hr.2.trans_lt hb')
    have hχr := L_real hχ h2 hx
    have hmr := L_real hm (mix_sq h2 h3) hx
    push_cast at hχr hmr
    change (P₂ ψ (2 - r)).re = 0 at hr0
    rw [show P₄ χ ψ (2 - r) = P₂ ψ (2 - r) * (χ.LFunction (2 - r) * (mix χ ψ).LFunction (2 - r)) by
      unfold P₄ P₂; ring]
    simp only [mul_re, mul_im, hr0, hχr, hmr, zero_mul, mul_zero, add_zero, sub_zero, le_refl]
  have ht := Hc _ q hq0 (reg_four hχ h2 hψ h3 hm) (HB d ψ hψ q χ hχ hm) hs
  rw [P₄, P₂_one, norm_mul, norm_mul] at ht
  have hm1 := norm_L_bound (s := 1) hm hε hε' (by norm_num; linarith)
  rw [norm_one, one_mul, one_re, add_comm 1, add_sub_cancel_right, Nat.cast_mul,
    Real.mul_rpow hq0.le hd'.le] at hm1
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold K
  convert mul_le_mul_of_nonneg_right hm1 (norm_nonneg (ψ.LFunction 1)) using 1
  ring

private theorem siegel (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, H⟩ := siegel_small (min (ε / 2) 1) (by positivity) (min_le_right _ _)
  refine ⟨c, hc, fun q _ χ hχ h2 => ?_⟩
  apply le_trans _ (H _ χ hχ h2)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (NeZero.pos q)) (by linarith [min_le_left (ε / 2) 1])) hc.le

end

end SiegelBound

-- Lower bound for the number of ordered, signed three-square representations.
-- Only radii squared congruent to 2 modulo 8 will be needed.
namespace Sphere
open NumberField NumberField.InfinitePlace MetaMathlibExt Filter Topology
noncomputable section

private abbrev char (D : ℤ) : DirichletCharacter ℂ (4 * D.natAbs) :=
  (jacobiChar D).ringHomComp (Int.castRingHom ℂ)

private lemma char_ne {D : ℤ} (hD : D < 0) : char D ≠ 1 := by
  have h : char D (-1) = -1 := by
    simp [char, MulChar.ringHomComp_apply, jacobiChar_neg_one hD.ne, Int.sign_eq_neg_one_of_neg hD]
  intro he
  rw [he, MulChar.one_apply (isUnit_one.neg)] at h; norm_num at h

private lemma char_sq (D : ℤ) : char D ^ 2 = 1 := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mp
  intro m
  unfold char
  rw [MulChar.ringHomComp_apply]
  rcases jacobiChar_isQuadratic D m with h | h | h <;> simp [h]

private lemma char_apply {D : ℤ} (hd : D % 2 = 0) (n : ℕ) :
    char D n = (kroneckerSym D n : ℂ) := by
  rw [char, MulChar.ringHomComp_apply, Int.coe_castRingHom]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · rw [show n = 2 * k by omega, kroneckerSym_mul D (by omega) 2 k, kroneckerSym_two,
      kroneckerAtTwo, ite_eq_left hd, zero_mul, Int.cast_zero]
    have hu : ¬ IsUnit ((2 * k : ℕ) : ZMod (4 * D.natAbs)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h => Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes h (dvd_mul_right _ _)
        (dvd_mul_of_dvd_left (by norm_num) _))
    rw [MulChar.map_nonunit _ hu]; simp
  · rw [jacobiChar_natCast D ho, kroneckerSym_eq_jacobiSym_of_odd D n ho]

private lemma res_eq {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {D : ℤ} (hD : D < 0) (hd : D % 2 = 0) (he : discr K = D) [NeZero (4 * D.natAbs)] :
    dedekindZeta_residue K = ‖(char D).LFunction 1‖ := by
  have hc := (DirichletCharacter.differentiable_LFunction (char_ne hD)).continuous
  have hw : Tendsto (fun s : ℝ => DirichletCharacter.LFunctionTrivChar₁ 1 s * (char D).LFunction s)
      (𝓝[>] 1) (𝓝 ((char D).LFunction 1)) := by
    have hh := ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.mul hc).comp
      Complex.continuous_ofReal
    simpa [Function.comp_def, DirichletCharacter.LFunctionTrivChar₁] using
      (hh.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  have hh : (dedekindZeta_residue K : ℂ) = (char D).LFunction 1 := by
    refine tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (hw.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs' : 1 < (s : ℂ).re := hs
    have hne : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    rw [dedekindZeta_eq_riemannZeta_mul_quadraticLSeries hK hs', he,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      DirichletCharacter.LFunction_eq_LSeries _ hs', mul_assoc]
    simp only [char_apply hd]
  rw [← hh, Complex.norm_of_nonneg (dedekindZeta_residue_pos K).le]

private lemma reg_eq {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) : Units.regulator K = 1 := by
  classical
  have hC : nrComplexPlaces K = 1 := by
    have h := IsTotallyComplex.finrank K; omega
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hC, IsTotallyComplex.nrRealPlaces_eq_zero]
  have hE (w : InfinitePlace K) : IsEmpty {v : InfinitePlace K // v ≠ w} :=
    ⟨fun v => v.2 ((Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim _ _)⟩
  have := hE (Units.dirichletUnitTheorem.w₀ (K := K))
  rw [Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]

private lemma exists_field {D : ℤ} (hD : D < 0) (hd : IsFundamentalDiscriminant D) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyComplex K),
      Module.finrank ℚ K = 2 ∧ discr K = D ∧ classNumber K = gaussClassNumber D := by
  have hneg : (D : ℚ) < 0 := by exact_mod_cast hD
  have : Fact (∀ t : ℚ, t ^ 2 ≠ (D : ℚ) + 0 * t) := by
    constructor; intro t; nlinarith
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let θ : K := QuadraticAlgebra.omega
  have hθ : θ ^ 2 = (D : K) := by
    unfold θ
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hΔ := discr_eq_of_sq_eq_fundamental hK hθ hd (by omega)
  have htc : IsTotallyComplex K := by
    constructor; intro v; rw [← InfinitePlace.not_isReal_iff_isComplex]; intro hv
    have h := congrArg (embedding_of_isReal hv) hθ
    rw [map_pow, map_intCast] at h
    exact (sq_nonneg _).not_gt (h.trans_lt (by exact_mod_cast hD))
  let z := Complex.I * (Real.sqrt |(D : ℝ)| : ℂ)
  have hz : z * z = (D : ℚ) • (1 : ℂ) + (0 : ℚ) • z := by
    have h : (D : ℝ) < 0 := by exact_mod_cast hD
    rw [← sq, zero_smul, add_zero, Rat.smul_def, mul_one]
    unfold z
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg h]
    push_cast; ring
  let σ : K →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨z, hz⟩
  have hσ : σ θ = z := by simp [σ, θ, QuadraticAlgebra.lift]
  refine ⟨K, inferInstance, inferInstance, htc, hK, hΔ, ?_⟩
  rw [classNumber, ← Nat.card_eq_fintype_card]
  apply natCard_classGroup_integralClosure_eq_gaussClassNumber hD σ.toRingHom hθ hσ
  have ht : θ ^ 2 = (discr K : K) := hθ.trans (congrArg (Int.cast : ℤ → K) hΔ.symm)
  simpa only [hΔ] using mem_integralClosure_iff_of_sq_eq_discr hK ht

-- Compare the residue of the quadratic Dedekind zeta function with the number of
-- reduced primitive forms. The torsion order enters only through its lower bound 1.
private theorem class_ineq {D : ℤ} [NeZero (4 * D.natAbs)] (hD : D < 0)
    (hf : IsFundamentalDiscriminant D) (h2 : D % 2 = 0) :
    ‖(char D).LFunction 1‖ * Real.sqrt |(D : ℝ)| ≤ 2 * Real.pi * gaussClassNumber D := by
  obtain ⟨K, _, _, _, hK, he, hc⟩ := exists_field hD hf
  have hC : nrComplexPlaces K = 1 := by
    have h := IsTotallyComplex.finrank K; omega
  rw [← res_eq hK hD h2 he, dedekindZeta_residue_def, reg_eq hK,
    IsTotallyComplex.nrRealPlaces_eq_zero, hC, pow_zero, pow_one, one_mul, mul_one, he, hc]
  have ht : (1 : ℝ) ≤ Units.torsionOrder K := by exact_mod_cast Units.torsionOrder_pos K
  have h : (D : ℝ) < 0 := by exact_mod_cast hD
  have hp : 0 < Real.sqrt |(D : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr h.ne)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2 * Real.pi * gaussClassNumber D * Real.sqrt |(D : ℝ)| by positivity)]

open MetaMathlibExt Finset

-- Forgetting the last coefficient is injective at fixed discriminant; each resulting
-- pair contributes at least 1/3 to the Hurwitz class number.
private lemma hurwitz_bound (m : ℕ) (hm : 0 < m) :
    (unweightedHurwitzClassNumber (-4 * m) : ℚ) ≤ 3 * Nat.hurwitzClassNumber (4 * m) := by
  let third (a b : ℤ) := ((↑(4 * m : ℕ) : ℤ) + b ^ 2) / (4 * a)
  let (a b c : ℤ) : Decidable (BinaryQuadraticForm.IsGaussReduced a b c) := by
    unfold BinaryQuadraticForm.IsGaussReduced; infer_instance
  let S := ((Icc 1 (↑(4 * m : ℕ) : ℤ)) ×ˢ (Icc (-(↑(4 * m : ℕ) : ℤ)) (↑(4 * m : ℕ) : ℤ))).filter
    (fun v => discrim v.1 v.2 (third v.1 v.2) = -(↑(4 * m : ℕ) : ℤ) ∧
      BinaryQuadraticForm.IsGaussReduced v.1 v.2 (third v.1 v.2))
  have hsub : reducedFormsOfDiscriminant (-4 * m) ⊆
    S.image (fun v => (v.1, v.2, third v.1 v.2)) := by
    rintro ⟨a, b, c⟩ h
    obtain ⟨hr, hd⟩ := GaussClassNumberTotient.mem_reducedForms.mp h
    change BinaryQuadraticForm.IsGaussReduced a b c at hr
    change discrim a b c = -4 * m at hd
    have ha := hr.pos
    have hl := hr.le
    have hb := hr.abs_le
    have he : ↑(4 * m : ℕ) + b ^ 2 = (4 : ℤ) * a * c := by
      push_cast; unfold discrim at hd; linarith
    have hv : third a b = c := by unfold third; rw [he, Int.mul_ediv_cancel_left _ (by omega)]
    have ha' : a ≤ (↑(4 * m : ℕ) : ℤ) := by
      have hab : b ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
      nlinarith
    refine mem_image.mpr ⟨(a, b), ?_, by simp [hv]⟩
    simp only [S, mem_filter, mem_product, mem_Icc, hv]
    have hbb := abs_le.mp hb
    push_cast; exact ⟨by omega, by linarith, hr⟩
  have hc : unweightedHurwitzClassNumber (-4 * m) ≤ S.card :=
    (card_le_card hsub).trans card_image_le
  apply le_trans (Nat.cast_le.mpr hc)
  have hn : 4 * m ≠ 0 := by positivity
  have hnot : ¬ (4 * m % 4 = 1 ∨ 4 * m % 4 = 2) := by omega
  rw [Nat.hurwitzClassNumber, ite_eq_right hn, ite_eq_right hnot]
  change (S.card : ℚ) ≤ 3 * ∑ v ∈ S, (if v.2 = 0 ∧ v.1 = third v.1 v.2 then 1 / 2 else
    if v.2 = v.1 ∧ v.1 = third v.1 v.2 then 1 / 3 else 1)
  rw [Finset.mul_sum, show (S.card : ℚ) = ∑ _ ∈ S, (1 : ℚ) by simp]
  exact sum_le_sum fun v _ => by split_ifs <;> norm_num

private lemma multiplier_ge (D : ℤ) (k : ℕ) (hk : 0 < k) :
    (k : ℤ) ≤ kroneckerClassMultiplier D k := by
  unfold kroneckerClassMultiplier
  have he : (∏ p ∈ k.primeFactors, (p : ℤ) ^ (k.factorization p)) = k := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hk.ne').symm
  apply he.ge.trans
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  rw [Finset.sum_range_succ]
  have h : jacobiSym D p ≤ 1 := by
    rcases jacobiSym.trichotomy D p with hx | hx | hx <;> omega
  have hh : 0 ≤ ∑ i ∈ Finset.range (k.factorization p), (p : ℤ) ^ i := by positivity
  linarith [mul_le_of_le_one_left hh h]

private lemma three_ge_class (g k : ℕ) (hg : Odd g) (hs : Squarefree g) (hk : Odd k) :
    k * gaussClassNumber (-8 * g) ≤ Nat.threeSquareRepresentationCount (2 * g * k ^ 2) := by
  have hg0 := hg.pos
  have hk0 := hk.pos
  have hm : 0 < 2 * g * k ^ 2 := by positivity
  have h1 := (unweightedHurwitzClassNumber_neg_four_mul_eq_classNumber
    (2 * g * k ^ 2) 1 g k (by simp) hg hs hk).2.2.2.2.2 (by decide)
  have h2 := hurwitz_bound _ hm
  rw [h1] at h2
  have he : kroneckerDiscriminant 1 g = -8 * g := by
    rw [kroneckerDiscriminant, ite_eq_right (by decide : ¬ Even (1 : ℕ))]
  rw [he] at h2
  norm_num only [Nat.reduceAdd, Nat.reduceDiv, pow_one,
    show (2 : ℚ) - 1 = 1 by norm_num, one_mul] at h2
  have h3 := Nat.threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n _ hm
    (by have : Odd (g * k ^ 2) := hg.mul hk.pow; rw [mul_assoc]; rw [Nat.odd_iff] at this; omega)
  have h4 : (k : ℚ) ≤ kroneckerClassMultiplier (-8 * g) k := by
    exact_mod_cast multiplier_ge (-8 * g) k hk0
  have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℚ) (gaussClassNumber (-8 * g)))
  have h6 := Nat.cast_nonneg (α := ℚ) (Nat.threeSquareRepresentationCount (2 * g * k ^ 2))
  exact_mod_cast (show (k : ℚ) * gaussClassNumber (-8 * g) ≤
      Nat.threeSquareRepresentationCount (2 * g * k ^ 2) by linarith)

-- Write n = 2gk² with g squarefree. The discriminant −8g is fundamental and the
-- multiplier for the square part is at least k, even for imprimitive representations.
private theorem sphere_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, n % 8 = 2 →
      c * Real.sqrt n * (n : ℝ) ^ (-ε) ≤ Nat.threeSquareRepresentationCount n := by
  obtain ⟨c, hc, H⟩ := SiegelBound.siegel ε hε
  refine ⟨c * (96 : ℝ) ^ (-ε) / (2 * Real.pi), by positivity, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  obtain ⟨g, k, hg, hk, he, hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n / 2 by omega)
  have hN : n = 2 * (k ^ 2 * g) := by omega
  have ho : Odd (k ^ 2 * g) := by rw [he, Nat.odd_iff]; omega
  obtain ⟨hk', hg'⟩ := Nat.odd_mul.mp ho
  have hkodd := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hk'
  let D : ℤ := -8 * g
  have hD : D < 0 := by unfold D; omega
  have hf : IsFundamentalDiscriminant D := by
    refine Or.inr ⟨-((2 * g : ℕ) : ℤ), by unfold D; push_cast; ring, ?_, ?_⟩
    · rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr hg', Nat.prime_two.squarefree, hs⟩
    · rw [Nat.odd_iff] at hg'; omega
  have hq : 4 * D.natAbs = 32 * g := by unfold D; omega
  have : NeZero (4 * D.natAbs) := ⟨by omega⟩
  have h1 := H _ (char D) (char_ne hD) (char_sq D)
  have h2 := class_ineq hD hf (by unfold D; omega)
  have h3 : (k : ℝ) * gaussClassNumber D ≤ Nat.threeSquareRepresentationCount n := by
    rw [show n = 2 * g * k ^ 2 by nlinarith]
    exact_mod_cast three_ge_class g k hg' hs hkodd
  have he' : (n : ℝ) = 2 * ((k : ℝ) ^ 2 * g) := by exact_mod_cast hN
  have h4 : Real.sqrt n ≤ (k : ℝ) * Real.sqrt |(D : ℝ)| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg (by exact_mod_cast hD : (D : ℝ) < 0)]
    unfold D; push_cast; nlinarith
  have h5 : (↑(4 * D.natAbs : ℕ) : ℝ) ≤ 96 * n := by
    have hg3 : g ≤ n / 2 := by rw [← he]; exact Nat.le_mul_of_pos_left g (by positivity)
    exact_mod_cast (by omega : 4 * D.natAbs ≤ 96 * n)
  have h6 : c * (96 : ℝ) ^ (-ε) * (n : ℝ) ^ (-ε) ≤ ‖(char D).LFunction 1‖ := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply le_trans _ h1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (show 0 < 4 * D.natAbs by omega)) h5 (by linarith)) hc.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = c * (96 : ℝ) ^ (-ε) * (n : ℝ) ^ (-ε) * Real.sqrt n := by ring
    _ ≤ ‖(char D).LFunction 1‖ * ((k : ℝ) * Real.sqrt |(D : ℝ)|) := by gcongr
    _ = k * (‖(char D).LFunction 1‖ * Real.sqrt |(D : ℝ)|) := by ring
    _ ≤ k * (2 * Real.pi * gaussClassNumber D) := by gcongr
    _ = k * (gaussClassNumber D : ℝ) * (2 * Real.pi) := by ring
    _ ≤ _ := by gcongr

end

end Sphere

-- For the exceptional residue class 7 modulo 8 we use Linnik's ergodic method:
-- integral half-turns on a sphere arrange congruences on one of its lattice points.
-- Yu. V. Linnik, *Ergodic Properties of Algebraic Fields*, Springer, 1968 (not read; unverified).
namespace Walk

private def Allowed (p : ℕ) : Prop := p = 1 ∨ p = 11 ∨ p = 17 ∨ p = 19

-- For N = 2pm these conditions suffice for both m and 3m. Writing a+b = 4u,
-- c = 4v and a−b = 6p²z gives pm = 4(u²+2v²) + 9p⁴z².
private def Hit (p N : ℕ) : Prop :=
  ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = N ∧ 4 ∣ a + b ∧ 4 ∣ c ∧ 6 * (p : ℤ) ^ 2 ∣ a - b

private lemma norm_div_sign {p a b u v : ℤ} (h : a ^ 2 + 2 * b ^ 2 = p) (hp : Prime p)
    (ha : ¬ p ∣ a) (hs : p ∣ a * u + 2 * b * v) :
    ∃ x y : ℤ, u ^ 2 + 2 * v ^ 2 = p * (x ^ 2 + 2 * y ^ 2) := by
  have hv : p ∣ a * v - b * u := by
    apply (hp.dvd_or_dvd (show p ∣ a * (a * v - b * u) from ?_)).resolve_left ha
    rw [show a * (a * v - b * u) = p * v - b * (a * u + 2 * b * v) by rw [← h]; ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs b)
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hv
  refine ⟨x, y, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  calc
    _ = (a * u + 2 * b * v) ^ 2 + 2 * (a * v - b * u) ^ 2 := by rw [← h]; ring
    _ = _ := by rw [hx, hy]; ring

private lemma norm_div {p a b u v : ℤ} (h : a ^ 2 + 2 * b ^ 2 = p) (hp : Prime p)
    (ha : ¬ p ∣ a) (hd : p ∣ u ^ 2 + 2 * v ^ 2) :
    ∃ x y : ℤ, u ^ 2 + 2 * v ^ 2 = p * (x ^ 2 + 2 * y ^ 2) := by
  have he : (a * u + 2 * b * v) * (a * u - 2 * b * v) =
    a ^ 2 * (u ^ 2 + 2 * v ^ 2) - 2 * v ^ 2 * p := by rw [← h]; ring
  have hd' : p ∣ (a * u + 2 * b * v) * (a * u - 2 * b * v) := by
    rw [he]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  rcases hp.dvd_or_dvd hd' with hh | hh
  · exact norm_div_sign h hp ha hh
  · simpa using norm_div_sign (u := u) (v := -v) h hp ha (by simpa [sub_eq_add_neg] using hh)

private lemma small_norm_div {p : ℕ} {u v : ℤ} (hp : Allowed p)
    (hd : (p : ℤ) ∣ 4 * (u ^ 2 + 2 * v ^ 2)) :
      ∃ x y : ℤ, u ^ 2 + 2 * v ^ 2 = p * (x ^ 2 + 2 * y ^ 2) := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨u, v, by simp⟩
  · exact norm_div (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num at hd ⊢; omega)
  · exact norm_div (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num at hd ⊢; omega)
  · exact norm_div (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num at hd ⊢; omega)

private lemma rep_norm {n q : ℕ} (hq : 0 < q) (x y z : ℤ)
    (h : (n : ℤ) = 4 * (x ^ 2 + 2 * y ^ 2) + (q : ℤ) ^ 3 * z ^ 2) : Rep n := by
  have he : n = (2 * x.natAbs) ^ 2 + 8 * y.natAbs ^ 2 + q ^ 3 * z.natAbs ^ 2 := by
    apply Int.ofNat_injective
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Int.natAbs_sq,
      mul_pow, Int.ofNat_eq_natCast]
    rw [h]; ring
  rw [he]
  exact rep_add_add (sq_eq_zero_or_isKFull _) (cube_sq (q := 2) (by decide) _) (cube_sq hq _)

private lemma hit_rep {p m : ℕ} (hp : Allowed p) (hh : Hit p (2 * p * m)) :
    Rep m ∧ Rep (3 * m) := by
  obtain ⟨a, b, c, h, ⟨u, hu⟩, ⟨v, rfl⟩, ⟨z, hz⟩⟩ := hh
  push_cast at h
  have he : (p : ℤ) * m = 4 * (u ^ 2 + 2 * v ^ 2) + 9 * (p : ℤ) ^ 4 * z ^ 2 := by
    have ha : a = 2 * u + 3 * (p : ℤ) ^ 2 * z := by linarith
    have hb : b = 2 * u - 3 * (p : ℤ) ^ 2 * z := by linarith
    rw [ha, hb] at h; linarith
  have hd : (p : ℤ) ∣ 4 * (u ^ 2 + 2 * v ^ 2) := ⟨m - 9 * (p : ℤ) ^ 3 * z ^ 2, by linarith⟩
  obtain ⟨x, y, hxy⟩ := small_norm_div hp hd
  have hp0 : 0 < p := by unfold Allowed at hp; omega
  have hm : (m : ℤ) = 4 * (x ^ 2 + 2 * y ^ 2) + 9 * (p : ℤ) ^ 3 * z ^ 2 := by
    rw [hxy] at he
    apply mul_left_cancel₀ (by positivity : (p : ℤ) ≠ 0)
    linarith
  exact ⟨rep_norm hp0 x y (3 * z) (by rw [hm]; ring),
    rep_norm (q := 3 * p) (by positivity) (x - 2 * y) (x + y) z (by push_cast; rw [hm]; ring)⟩

private lemma square8 (x : ℤ) : (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨
    (x % 4 = 0 ∧ x ^ 2 % 8 = 0) ∨ x ^ 2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have h1 := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases h : x % 8 <;> norm_num <;> omega

private lemma rep_81 {m : ℕ} (hm : m % 8 = 7) : Rep (81 * m) := by
  have hne : ¬ ∃ a b : ℕ, 6 * m = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, h⟩
    cases a with
    | zero => simp only [pow_zero, one_mul] at h; omega
    | succ a => rw [pow_succ, mul_right_comm] at h; omega
  obtain ⟨x, y, z, h⟩ :=
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven (6 * m) hne
  have he : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 6 * m := by exact_mod_cast h
  have hl (a b c : ℤ) (hs : a ^ 2 + b ^ 2 + c ^ 2 = 6 * m)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 4 = 0) :
      Hit 1 (2 * 1 * (27 * m)) := by
    by_cases hab : (a + b) % 4 = 0
    · refine ⟨3 * a, 3 * b, 3 * c, by push_cast; linarith, by omega, by omega, by norm_num; omega⟩
    · refine ⟨3 * a, -3 * b, 3 * c, by push_cast; linarith, by omega, by omega, by norm_num; omega⟩
  rw [show 81 * m = 3 * (27 * m) by ring]
  apply (hit_rep (p := 1) (.inl rfl) ?_).2
  have H : ((x : ℤ) % 4 = 0 ∧ (y : ℤ) % 2 = 1 ∧ (z : ℤ) % 2 = 1) ∨
      ((y : ℤ) % 4 = 0 ∧ (x : ℤ) % 2 = 1 ∧ (z : ℤ) % 2 = 1) ∨
      ((z : ℤ) % 4 = 0 ∧ (x : ℤ) % 2 = 1 ∧ (y : ℤ) % 2 = 1) := by
    have := square8 x; have := square8 y; have := square8 z; omega
  rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hl y z x (by linarith) h2 h3 h1
  · exact hl x z y (by linarith) h2 h3 h1
  · exact hl x y z he h2 h3 h1

private def Hitting : Prop := ∀ᶠ N : ℕ in Filter.atTop, N % 8 = 2 → N % 3 = 2 →
    ∀ p : ℕ, Allowed p → Hit p N

-- When 3 divides n exactly once use m = n/3; otherwise use m = n. The choice of p
-- ensures that 2pm is 2 modulo both 8 and 3.
private lemma hit_low {M n : ℕ} (h : ∀ N ≥ M, N % 8 = 2 → N % 3 = 2 →
    ∀ p : ℕ, Allowed p → Hit p N) (hn : n % 8 = 7) (hn' : 3 * M ≤ n) (h9 : ¬ 9 ∣ n) : Rep n := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    by_cases h1 : m % 3 = 1
    · exact (hit_rep (m := m) (p := 1) (.inl rfl) (h _ (by omega) (by omega) (by omega)
        _ (.inl rfl))).2
    · have hp : Allowed 17 := by unfold Allowed; omega
      exact (hit_rep (m := m) hp (h _ (by omega) (by omega) (by omega) _ hp)).2
  by_cases h1 : n % 3 = 1
  · have hp : Allowed 19 := by unfold Allowed; omega
    exact (hit_rep (m := n) hp (h _ (by omega) (by omega) (by omega) _ hp)).1
  · have hp : Allowed 11 := by unfold Allowed; omega
    exact (hit_rep (m := n) hp (h _ (by omega) (by omega) (by omega) _ hp)).1

private lemma reduction (h : Hitting) : ∀ᶠ n : ℕ in Filter.atTop, n % 8 = 7 → Rep n := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h
  filter_upwards [Filter.eventually_ge_atTop (27 * M)] with n hn h7
  by_cases h81 : 81 ∣ n
  · obtain ⟨m, rfl⟩ := h81
    exact rep_81 (by omega)
  by_cases h9 : 9 ∣ n
  · obtain ⟨m, rfl⟩ := h9
    exact rep_prime_square Nat.prime_three (hit_low hM (by omega) (by omega) (by omega))
  exact hit_low hM h7 (by omega) h9

open Finset Filter
private abbrev V := (ℤ × ℤ) × ℤ

private def dot (x y : V) := x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2

private def S (n : ℕ) : Finset V :=
  (((Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n) ×ˢ Icc (-(n : ℤ)) n).filter (fun x => dot x x = n))

private lemma card_S (n : ℕ) : (S n).card = Nat.threeSquareRepresentationCount n := by
  unfold S Nat.threeSquareRepresentationCount
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [dot, sq]

-- Count pairs with inner product n modulo a power of 3 comparable with √n.
private def energy (n : ℕ) : ℕ :=
  (((S n) ×ˢ (S n)).filter (fun w => (9 : ℤ) ^ (Nat.log 81 n) ∣ (n : ℤ) - dot w.1 w.2)).card

private def cross (x y : V) : V := ((x.1.2 * y.2 - x.2 * y.1.2, x.2 * y.1.1 - x.1.1 * y.2),
  x.1.1 * y.1.2 - x.1.2 * y.1.1)

private def mult (a : ℤ) (x : V) : V := ((a * x.1.1, a * x.1.2), a * x.2)

private def plus (x y : V) : V := ((x.1.1 + y.1.1, x.1.2 + y.1.2), x.2 + y.2)

private def minus (x y : V) : V := ((x.1.1 - y.1.1, x.1.2 - y.1.2), x.2 - y.2)

private def prim (x : V) : Prop := ∃ l, dot x l = 1

private lemma dot_self (x : V) : dot x x = x.1.1 ^ 2 + x.1.2 ^ 2 + x.2 ^ 2 := by simp [dot, sq]

private lemma dot_nonneg (x : V) : 0 ≤ dot x x := by rw [dot_self]; positivity

private lemma dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring

private lemma dot_mult (a : ℤ) (x y : V) : dot (mult a x) y = a * dot x y := by
  simp only [dot, mult]; ring

private lemma dot_mult' (a : ℤ) (x y : V) : dot x (mult a y) = a * dot x y := by
  simp only [dot, mult]; ring

private lemma dot_plus (x y z : V) : dot (plus x y) z = dot x z + dot y z := by
  simp only [dot, plus]; ring

private lemma dot_plus' (x y z : V) : dot x (plus y z) = dot x y + dot x z := by
  simp only [dot, plus]; ring

private lemma dot_minus (x y z : V) : dot (minus x y) z = dot x z - dot y z := by
  simp only [dot, minus]; ring

private lemma dot_minus' (x y z : V) : dot x (minus y z) = dot x y - dot x z := by
  simp only [dot, minus]; ring

private lemma cross_dot (x y : V) : dot (cross x y) x = 0 := by simp only [dot, cross]; ring

private lemma cross_dot' (x y : V) : dot (cross x y) y = 0 := by simp only [dot, cross]; ring

private lemma norm_cross (x y : V) : dot (cross x y) (cross x y) =
    dot x x * dot y y - dot x y ^ 2 := by simp only [dot, cross]; ring

private lemma dot_eq_zero {x : V} (h : dot x x = 0) : x = 0 := by
  rw [dot_self] at h
  have h1 : x.1.1 = 0 := by nlinarith [sq_nonneg x.1.2, sq_nonneg x.2]
  have h2 : x.1.2 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.2]
  have h3 : x.2 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2]
  exact Prod.ext (Prod.ext h1 h2) h3

private lemma mult_inj {u v : V} {a : ℤ} (ha : a ≠ 0) (h : mult a u = mult a v) : u = v := by
  simpa [mult, Prod.ext_iff, ha] using h

private lemma primitive_split {x : V} (hx : 0 < dot x x) :
    ∃ (a : ℕ) (u : V), 0 < a ∧ prim u ∧ x = mult a u := by
  obtain ⟨⟨i, j⟩, k⟩ := x
  let d := Int.gcd i j
  let a := Int.gcd (d : ℤ) k
  obtain ⟨u, hu⟩ := (Int.gcd_dvd_left (d : ℤ) k).trans (Int.gcd_dvd_left i j)
  obtain ⟨v, hv⟩ := (Int.gcd_dvd_left (d : ℤ) k).trans (Int.gcd_dvd_right i j)
  obtain ⟨w, hw⟩ := Int.gcd_dvd_right (d : ℤ) k
  change i = (a : ℤ) * u at hu
  change j = (a : ℤ) * v at hv
  change k = (a : ℤ) * w at hw
  have ha : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hu hv hw
    simp [dot, hu, hv, hw] at hx
  refine ⟨a, ((u, v), w), ha, ?_, Prod.ext (Prod.ext hu hv) hw⟩
  refine ⟨((Int.gcdA i j * Int.gcdA d k, Int.gcdB i j * Int.gcdA d k), Int.gcdB d k), ?_⟩
  apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega)
  dsimp only [dot]
  have he : (a : ℤ) = (d : ℤ) * Int.gcdA d k + k * Int.gcdB d k := Int.gcd_eq_gcd_ab _ _
  have hf : (d : ℤ) = i * Int.gcdA i j + j * Int.gcdB i j := Int.gcd_eq_gcd_ab _ _
  linear_combination -he - Int.gcdA d k * hf - Int.gcdA i j * Int.gcdA d k * hu -
    Int.gcdB i j * Int.gcdA d k * hv - Int.gcdB d k * hw

-- Write an independent pair as au, bu+cw with primitive cross product u×w.
-- The first coordinate of the second vector can be reduced modulo c.
private lemma primitive_second {u y : V} (hu : prim u) (h : 0 < dot (cross u y) (cross u y)) :
    ∃ (c : ℕ) (b : ℤ) (w : V), 0 < c ∧ 0 ≤ b ∧ b < c ∧ prim (cross u w) ∧
      y = plus (mult b u) (mult c w) := by
  obtain ⟨l, hl⟩ := hu
  obtain ⟨c, z, hc, hz, he⟩ := primitive_split h
  let b := dot y l % (c : ℤ)
  let w := plus (cross z l) (mult (dot y l / (c : ℤ)) u)
  have ht : cross (cross u y) l = minus (mult (dot u l) y) (mult (dot y l) u) := by
    ext <;> simp only [dot, cross, mult, minus] <;> ring
  have hw : y = plus (mult b u) (mult c w) := by
    rw [hl, he] at ht
    have hv : dot y l = b + c * (dot y l / (c : ℤ)) := (Int.emod_add_mul_ediv _ _).symm
    simp only [w, cross, plus, mult, minus, Prod.mk.injEq] at ht ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    ext
    · linear_combination -h1 + u.1.1 * hv
    · linear_combination -h2 + u.1.2 * hv
    · linear_combination -h3 + u.2 * hv
  have hwz : cross u w = z := by
    apply mult_inj (show (c : ℤ) ≠ 0 by omega)
    rw [← he, hw]; ext <;> simp only [cross, mult, plus] <;> ring
  exact ⟨c, b, w, hc, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    hwz.symm ▸ hz, hw⟩

private def Gram (u w : V) : ℤ × ℤ × ℤ := (dot u u, dot u w, dot w w)

private def discr (G : ℤ × ℤ × ℤ) : ℤ := G.1 * G.2.2 - G.2.1 ^ 2

private lemma det_eq (u w : V) : dot (cross u w) (cross u w) = discr (Gram u w) :=
  norm_cross _ _

private lemma completion_norm (u w k : V) :
    dot k k * discr (Gram u w) = dot (cross u w) k ^ 2 +
      dot w w * (dot u k) ^ 2 - 2 * dot u w * dot u k * dot w k + dot u u * (dot w k) ^ 2 := by
  simp only [discr, Gram, dot, cross]; ring

private lemma completion_exists {u w : V} (h : prim (cross u w)) (d e : ℤ) :
    ∃ k : V, dot u k = d ∧ dot w k = e := by
  obtain ⟨l, hl⟩ := h
  refine ⟨plus (mult d (cross w l)) (mult e (cross l u)), ?_, ?_⟩
  · rw [dot_plus', dot_mult', dot_mult', dot_comm u (cross l u), cross_dot']
    have he : dot u (cross w l) = dot (cross u w) l := by simp only [dot, cross]; ring
    rw [he, hl]; ring
  · rw [dot_plus', dot_mult', dot_mult', dot_comm w (cross w l), cross_dot]
    have he : dot w (cross l u) = dot (cross u w) l := by simp only [dot, cross]; ring
    rw [he, hl]; ring

private lemma equal_form_expression {u w a b k l : V} (h : Gram u w = Gram a b)
    (hu : dot u k = dot a l) (hw : dot w k = dot b l) :
    dot k k * discr (Gram u w) - dot (cross u w) k ^ 2 =
      dot l l * discr (Gram a b) - dot (cross a b) l ^ 2 := by
  simp only [Gram, Prod.mk.injEq] at h
  rw [completion_norm, completion_norm, hu, hw, h.1, h.2.1, h.2.2]; ring

-- Compare two primitive frames with the same Gram matrix. Match the first two inner
-- products of a completing vector; its last one is a square root of unity modulo the
-- determinant. The resulting label r permits a completion with determinant one.
private lemma frame_choice {a b l u w : V} (hl : dot (cross a b) l = 1)
    (h : Gram u w = Gram a b) (hz : prim (cross u w))
    (hm : 0 < discr (Gram a b)) :
    ∃ (r : ℤ) (k : V), 0 ≤ r ∧ r < discr (Gram a b) ∧ discr (Gram a b) ∣ r ^ 2 - 1 ∧
      dot (cross u w) k = 1 ∧ dot u k = r * dot a l ∧ dot w k = r * dot b l := by
  let z := cross u w
  let m := discr (Gram a b)
  obtain ⟨y, hy1, hy2⟩ := completion_exists hz (dot a l) (dot b l)
  have he := equal_form_expression h hy1 hy2
  rw [hl, h] at he
  let r := dot z y % m
  have hdiv : m ∣ r * dot z y - 1 := by
    refine ⟨dot y y - dot l l - (dot z y / m) * dot z y, ?_⟩
    have hh : dot y y * m - dot z y ^ 2 = dot l l * m - 1 ^ 2 := he
    have hd : r + m * (dot z y / m) = dot z y := Int.emod_add_mul_ediv _ _
    linear_combination dot z y * hd - hh
  obtain ⟨t, ht⟩ := hdiv
  have hr : m ∣ r ^ 2 - 1 := by
    refine ⟨t - r * (dot z y / m), ?_⟩
    have hd : r + m * (dot z y / m) = dot z y := Int.emod_add_mul_ediv _ _
    linear_combination ht + r * hd
  refine ⟨r, minus (mult r y) (mult t z), Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm,
    hr, ?_, ?_, ?_⟩
  · change dot z _ = _
    rw [dot_minus', dot_mult', dot_mult',
      show dot z z = m by rw [show z = cross u w from rfl, det_eq, h]]
    linarith
  · rw [dot_minus', dot_mult', dot_mult', hy1, dot_comm u z, cross_dot]; ring
  · rw [dot_minus', dot_mult', dot_mult', hy2, dot_comm w z, cross_dot']; ring

private def span3 (x u w k : V) := plus (plus (mult x.1.1 u) (mult x.1.2 w)) (mult x.2 k)

private def coor (u w k x : V) : V := ((dot (cross w k) x, dot (cross k u) x), dot (cross u w) x)

private lemma span_coor {u w k : V} (hu : dot (cross u w) k = 1) (x : V) :
    span3 (coor u w k x) u w k = x := by
  have h : span3 (coor u w k x) u w k = mult (dot (cross u w) k) x := by
    ext <;> simp only [span3, coor, plus, mult, cross, dot] <;> ring
  rw [h, hu]; simp [mult]

private lemma coor_span {u w k : V} (hu : dot (cross u w) k = 1) (x : V) :
    coor u w k (span3 x u w k) = x := by
  have h : coor u w k (span3 x u w k) = mult (dot (cross u w) k) x := by
    ext <;> simp only [span3, coor, plus, mult, cross, dot] <;> ring
  rw [h, hu]; simp [mult]

private lemma norm_span {u w k a b l : V} (h : Gram u w = Gram a b)
    (hk : dot (cross u w) k = 1) (hl : dot (cross a b) l = 1)
    (hu : dot u k = dot a l) (hw : dot w k = dot b l) (hm : 0 < discr (Gram a b)) (x : V) :
    dot (span3 x u w k) (span3 x u w k) = dot (span3 x a b l) (span3 x a b l) := by
  have he := equal_form_expression h hu hw
  rw [hk, hl, h] at he
  have hkl : dot k k = dot l l := mul_right_cancel₀ hm.ne' (by linarith)
  simp only [Gram, Prod.mk.injEq] at h
  simp only [span3, dot_plus, dot_plus', dot_mult, dot_mult', dot_comm k u, dot_comm k w,
    dot_comm w u, dot_comm l a, dot_comm l b, dot_comm b a, hu, hw, hkl, h.1, h.2.1, h.2.2]

private def e1 : V := ((1, 0), 0)

private def e2 : V := ((0, 1), 0)

private def e3 : V := ((0, 0), 1)

private def code (u w k a b l : V) : V × V × V :=
  (span3 (coor u w k e1) a b l, span3 (coor u w k e2) a b l, span3 (coor u w k e3) a b l)

private lemma code_inj {u w k u' w' k' a b l : V}
    (hk : dot (cross u w) k = 1) (hk' : dot (cross u' w') k' = 1) (hl : dot (cross a b) l = 1)
    (he : code u w k a b l = code u' w' k' a b l) : u = u' ∧ w = w' := by
  have inj := Function.LeftInverse.injective (show Function.LeftInverse (coor a b l)
    (fun x => span3 x a b l) from coor_span hl)
  simp only [code, Prod.mk.injEq] at he
  have h1 := inj he.1
  have h2 := inj he.2.1
  have h3 := inj he.2.2
  have hf : coor u w k = coor u' w' k' := by
    funext x
    have hid (U W K : V) : coor U W K x =
      span3 x (coor U W K e1) (coor U W K e2) (coor U W K e3) := by
      ext <;> simp only [coor, e1, e2, e3, span3, dot, plus, mult] <;> ring
    rw [hid u w k, hid u' w' k', h1, h2, h3]
  have heq (x : V) : span3 x u w k = span3 x u' w' k' := by
    have h := span_coor hk' (span3 x u w k)
    rw [← hf, coor_span hk] at h
    exact h.symm
  exact ⟨by simpa [span3, e1, plus, mult] using heq e1,
    by simpa [span3, e2, plus, mult] using heq e2⟩

private lemma counting {α β : Type} (s : Finset α) (t : Finset β) (R : β → α → Prop) (B : ℕ)
    (h : ∀ x ∈ s, ∃ j ∈ t, R j x)
    (hB : ∀ j ∈ t, ∀ U : Finset α, U ⊆ s → (∀ x ∈ U, R j x) → U.card ≤ B) :
    s.card ≤ t.card * B := by
  classical
  have hsub : s ⊆ t.biUnion (fun j => s.filter (R j)) := by
    intro x hx
    obtain ⟨j, hj, he⟩ := h x hx
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hx, he⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun j hj => hB j hj _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2

private lemma inj_count {α β : Type} (s : Finset α) (t : Finset β) (R : β → α → Prop)
    (h : ∀ x ∈ s, ∃ j ∈ t, R j x)
    (hi : ∀ j ∈ t, ∀ x ∈ s, ∀ y ∈ s, R j x → R j y → x = y) : s.card ≤ t.card := by
  simpa using counting s t R 1 h (fun j hj U hs he => card_le_one.mpr fun x hx y hy =>
    hi j hj x (hs hx) y (hs hy) (he x hx) (he y hy))

private def frames (P : V × V) (d e : ℤ) (k : V) : Prop :=
  dot (cross P.1 P.2) k = 1 ∧ dot P.1 k = d ∧ dot P.2 k = e

-- With a common completed Gram matrix, the images of the standard basis determine
-- the frame. Three boxes of side 3 suffice to count these unit vectors.
private lemma count_orbit (U : Finset (V × V)) (G : ℤ × ℤ × ℤ) (d e : ℤ) (hm : 0 < discr G)
    (hG : ∀ x ∈ U, Gram x.1 x.2 = G) (he : ∀ x ∈ U, ∃ k, frames x d e k) :
    U.card ≤ 27 ^ 3 := by
  classical
  rcases U.eq_empty_or_nonempty with h | ⟨P, hP⟩
  · simp [h]
  obtain ⟨l, hl, hd, he'⟩ := he P hP
  let B : Finset V := (Icc (-1 : ℤ) 1 ×ˢ Icc (-1 : ℤ) 1) ×ˢ Icc (-1 : ℤ) 1
  have h1 (v : V) (hv : dot v v = 1) : v ∈ B := by
    rw [dot_self] at hv
    simp only [B, mem_product, mem_Icc]
    have := sq_nonneg v.1.1; have := sq_nonneg v.1.2; have := sq_nonneg v.2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hc : (B ×ˢ B ×ˢ B).card = 27 ^ 3 := by norm_num [B, Int.card_Icc]
  rw [← hc]
  apply inj_count U _ (fun j x => ∃ k, dot (cross x.1 x.2) k = 1 ∧ code x.1 x.2 k P.1 P.2 l = j)
  · intro x hx
    obtain ⟨k, hk, hk1, hk2⟩ := he x hx
    have hh (v : V) (hv : dot v v = 1) : span3 (coor x.1 x.2 k v) P.1 P.2 l ∈ B := by
      apply h1
      rw [← norm_span ((hG x hx).trans (hG P hP).symm) hk hl (hk1.trans hd.symm)
        (hk2.trans he'.symm) (by rwa [hG P hP]), span_coor hk, hv]
    refine ⟨code x.1 x.2 k P.1 P.2 l, ?_, k, hk, rfl⟩
    rw [code, mem_product]
    refine ⟨hh e1 (by decide), ?_⟩
    rw [mem_product]
    exact ⟨hh e2 (by decide), hh e3 (by decide)⟩
  · rintro j _ x _ y _ ⟨k, hk, rfl⟩ ⟨k', hk', h⟩
    obtain ⟨e₁, e₂⟩ := code_inj hk' hk hl h
    exact Prod.ext e₁.symm e₂.symm

private def rootsOne (m : ℤ) : Finset ℤ := (Ico 0 m).filter (fun r => m ∣ r ^ 2 - 1)

-- A root x of 1 is determined by gcd(x−1,m) and which half of [0,m) contains x.
private lemma roots_count (m : ℤ) (hm : 0 < m) : (rootsOne m).card ≤ m.toNat.divisors.card * 2 := by
  have hc : (m.toNat.divisors ×ˢ range 2).card = m.toNat.divisors.card * 2 := by simp
  rw [← hc]
  apply inj_count _ _ (fun j r => j = (Int.gcd (r - 1) m, (2 * r / m).toNat))
  · intro r hr
    obtain ⟨hr, _⟩ := mem_filter.mp hr
    rw [mem_Ico] at hr
    have hd : Int.gcd (r - 1) m ∣ m.toNat := by
      have h := Int.gcd_dvd_right (r - 1) m
      exact_mod_cast (show (↑(Int.gcd (r - 1) m) : ℤ) ∣ (m.toNat : ℤ)
        by rwa [Int.toNat_of_nonneg hm.le])
    have hl : 2 * r / m < 2 := (Int.ediv_lt_iff_lt_mul hm).mpr (by linarith)
    exact ⟨_, mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, mem_range.mpr (by omega)⟩, rfl⟩
  · rintro j _ x hx y hy rfl he
    obtain ⟨hx, hxx⟩ := mem_filter.mp hx
    obtain ⟨hy, hyy⟩ := mem_filter.mp hy
    rw [mem_Ico] at hx hy
    simp only [Prod.mk.injEq] at he
    have hd : m ∣ 2 * (x - y) := by
      have hd1 (z : ℤ) (hz : m ∣ z ^ 2 - 1) : m ∣ (Int.gcd (z - 1) m : ℤ) * (z + 1) := by
        rw [Int.gcd_eq_gcd_ab, add_mul]
        exact dvd_add
          (by
            rw [mul_right_comm, show (z - 1) * (z + 1) = z ^ 2 - 1 by ring]
            exact dvd_mul_of_dvd_left hz _)
          ((dvd_mul_right m _).mul_right _)
      have hy1 := hd1 y hyy
      rw [← he.1] at hy1
      obtain ⟨k, hk⟩ := Int.gcd_dvd_left (x - 1) m
      have hy2 : m ∣ (x - 1) * (y + 1) := by
        rw [hk, mul_right_comm]; exact hy1.mul_right k
      rw [show 2 * (x - y) = 2 * ((x - 1) * (y + 1)) - (x ^ 2 - 1)
        - (y ^ 2 - 1) + (x - y) ^ 2 by ring]
      have hg : (Int.gcd (x - 1) m : ℤ) ∣ (x - y) := by
        rw [show x - y = x - 1 - (y - 1) by ring]
        exact dvd_sub (Int.gcd_dvd_left _ _) (by rw [he.1]; exact Int.gcd_dvd_left _ _)
      obtain ⟨u, hu⟩ := hg
      have hm1 := dvd_sub (hd1 x hxx) hy1
      rw [← mul_sub, add_sub_add_right_eq_sub] at hm1
      have hxy : m ∣ (x - y) ^ 2 := by
        rw [show (x - y) ^ 2 = (Int.gcd (x - 1) m : ℤ) * (x - y) * u by rw [hu]; ring]
        exact hm1.mul_right u
      exact dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hy2 _) hxx) hyy) hxy
    have h1 := Int.ediv_nonneg (by linarith : 0 ≤ 2 * x) hm.le
    have h2 := Int.ediv_nonneg (by linarith : 0 ≤ 2 * y) hm.le
    have heq : 2 * x / m = 2 * y / m := by omega
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
      (show m ∣ 2 * x - 2 * y by rw [← mul_sub]; exact hd))
    have h01 := Int.emod_add_mul_ediv (2 * x) m
    have h02 := Int.emod_add_mul_ediv (2 * y) m
    rw [hmod, heq] at h01
    omega

private lemma count_gram (U : Finset (V × V)) (G : ℤ × ℤ × ℤ) (hm : 0 < discr G)
    (hG : ∀ x ∈ U, Gram x.1 x.2 = G) (hp : ∀ x ∈ U, prim (cross x.1 x.2)) :
    U.card ≤ ((discr G).toNat.divisors.card * 2) * 27 ^ 3 := by
  rcases U.eq_empty_or_nonempty with h | ⟨P, hP⟩
  · simp [h]
  obtain ⟨l, hl⟩ := hp P hP
  apply le_trans _ (Nat.mul_le_mul_right _ (roots_count _ hm))
  apply counting U (rootsOne (discr G))
    (fun r x => ∃ k, frames x (r * dot P.1 l) (r * dot P.2 l) k) (27 ^ 3)
  · intro x hx
    have hg := hG P hP
    obtain ⟨r, k, hr, hr', hd, hk⟩ :=
      frame_choice hl ((hG x hx).trans hg.symm) (hp x hx) (by rwa [hg])
    rw [hg] at hr' hd
    exact ⟨r, mem_filter.mpr ⟨mem_Ico.mpr ⟨hr, hr'⟩, hd⟩, k, hk⟩
  · intro r _ U' hs he
    exact count_orbit U' G _ _ hm (fun x hx => hG x (hs hx)) he

private def pack (a c : ℕ) (b : ℤ) (P : V × V) : V × V :=
  (mult a P.1, plus (mult b P.1) (mult c P.2))

private def PairData (n t : ℤ) (P : V × V) :=
  dot P.1 P.1 = n ∧ dot P.1 P.2 = t ∧ dot P.2 P.2 = n

private def InFrame (a c : ℕ) (b : ℤ) (X : V × V) :=
  0 ≤ b ∧ b < c ∧ ∃ P, prim (cross P.1 P.2) ∧ X = pack a c b P

private lemma equations {a c : ℕ} {b n t : ℤ} {P : V × V}
    (h : PairData n t (pack a c b P)) :
    (a : ℤ) ^ 2 * dot P.1 P.1 = n ∧ (a : ℤ) * (b * dot P.1 P.1 + c * dot P.1 P.2) = t ∧
    b ^ 2 * dot P.1 P.1 + 2 * b * c * dot P.1 P.2 + (c : ℤ) ^ 2 * dot P.2 P.2 = n := by
  unfold PairData pack at h
  simp only [dot_plus, dot_plus', dot_mult, dot_mult', dot_comm P.2 P.1] at h
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

private lemma index_eq {a c : ℕ} {b n t : ℤ} {P : V × V}
    (h : PairData n t (pack a c b P)) :
      ((a : ℤ) * c) ^ 2 * discr (Gram P.1 P.2) = n ^ 2 - t ^ 2 := by
  obtain ⟨ha, hb, hc⟩ := equations h
  unfold discr Gram; dsimp only
  rw [sq n]
  conv_rhs => lhs; lhs; rw [← ha]
  conv_rhs => lhs; rhs; rw [← hc]
  rw [← hb]; ring

private lemma gram_eq {a c : ℕ} {b n t : ℤ} {P Q : V × V} (ha : 0 < a) (hc : 0 < c)
    (h : PairData n t (pack a c b P)) (h' : PairData n t (pack a c b Q)) :
    Gram P.1 P.2 = Gram Q.1 Q.2 := by
  obtain ⟨h1, h2, h3⟩ := equations h
  obtain ⟨k1, k2, k3⟩ := equations h'
  have h4 := mul_left_cancel₀ (show (a : ℤ) ^ 2 ≠ 0 by positivity) (h1.trans k1.symm)
  rw [h4] at h2 h3
  have h5 := mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
    (add_left_cancel (mul_left_cancel₀ (show (a : ℤ) ≠ 0 by positivity) (h2.trans k2.symm)))
  rw [h5] at h3
  have h6 :=
    mul_left_cancel₀ (show (c : ℤ) ^ 2 ≠ 0 by positivity) (add_left_cancel (h3.trans k3.symm))
  simp only [Gram, h4, h5, h6]

private lemma gram_bound {n t : ℤ} (hΔ : 0 < n ^ 2 - t ^ 2) {a c : ℕ} (ha : 0 < a)
    (hc : 0 < c) (b : ℤ) (U : Finset (V × V)) (hs : ∀ x ∈ U, PairData n t x)
    (hi : ∀ x ∈ U, InFrame a c b x) :
    U.card ≤ ((n ^ 2 - t ^ 2).toNat.divisors.card * 2) * 27 ^ 3 := by
  classical
  rcases U.eq_empty_or_nonempty with h | ⟨X, hX⟩
  · simp [h]
  obtain ⟨_, _, P, _, he⟩ := hi X hX
  have hp : PairData n t (pack a c b P) := he ▸ hs X hX
  have heq := index_eq hp
  let G := Gram P.1 P.2
  have hG : 0 < discr G := pos_of_mul_pos_right (heq.symm ▸ hΔ) (sq_nonneg ((a : ℤ) * c))
  have hd : (discr G).toNat ∣ (n ^ 2 - t ^ 2).toNat := by
    refine Int.natCast_dvd_natCast.mp ?_
    rw [Int.toNat_of_nonneg hG.le, Int.toNat_of_nonneg hΔ.le, ← heq]
    exact dvd_mul_left _ _
  have hcard : (discr G).toNat.divisors.card ≤ (n ^ 2 - t ^ 2).toNat.divisors.card := by
    apply card_le_card
    intro m hm
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hm).1.trans hd, by omega⟩
  choose! Y hY using fun x hx => (hi x hx).2.2
  have hsub : U.card ≤ (U.image Y).card := by
    rw [card_image_of_injOn]
    exact fun x hx y hy h => (hY x hx).2.trans (by rw [h, ← (hY y hy).2])
  refine hsub.trans ((count_gram _ G hG ?_ ?_).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hcard)))
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
    exact gram_eq ha hc (by rw [← (hY x hx).2]; exact hs _ hx) hp
  · intro Q hQ; obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ; exact (hY _ hx).1

-- For fixed indices a,c the admissible b lie in one class after multiplying by
-- gcd(n,t) modulo c. Separate them by the quotient on division by c.
private lemma bucket_inj {a c : ℕ} {n t b b' : ℤ} {P Q : V × V}
    (ha : 0 < a) (hn : 0 < n)
    (h : PairData n t (pack a c b P)) (h' : PairData n t (pack a c b' Q))
    (hb : b * Int.gcd n t / c = b' * Int.gcd n t / c) : b = b' := by
  obtain ⟨h1, h2, _⟩ := equations h
  obtain ⟨k1, k2, _⟩ := equations h'
  have h4 := mul_left_cancel₀ (show (a : ℤ) ^ 2 ≠ 0 by positivity) (h1.trans k1.symm)
  rw [← h4] at k2
  have h5 := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by positivity) (h2.trans k2.symm)
  have hd : (c : ℤ) ∣ (b - b') * dot P.1 P.1 := ⟨dot Q.1 Q.2 - dot P.1 P.2, by linarith⟩
  have hn' : (c : ℤ) ∣ (b - b') * n := by
    rw [← h1, mul_left_comm]; exact hd.mul_left _
  have ht' : (c : ℤ) ∣ (b - b') * t := by
    rw [← h2, mul_left_comm, mul_add, mul_left_comm (b - b') b, mul_left_comm (b - b') (c : ℤ)]
    exact dvd_mul_of_dvd_right (dvd_add (hd.mul_left b) (dvd_mul_right _ _)) _
  have hg : (c : ℤ) ∣ b * Int.gcd n t - b' * Int.gcd n t := by
    rw [← sub_mul, Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc (b - b') t]
    exact dvd_add (hn'.mul_right _) (ht'.mul_right _)
  have hg0 : (Int.gcd n t : ℤ) ≠ 0 := by
    have := Int.gcd_dvd_left n t
    intro hg0; rw [hg0, zero_dvd_iff] at this; omega
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hg)
  have hm := Int.emod_add_mul_ediv (b * Int.gcd n t) c
  rw [hb, he, Int.emod_add_mul_ediv] at hm
  exact mul_right_cancel₀ hg0 hm.symm

private lemma same_index_bound {n t : ℤ} (hn : 0 < n) (hΔ : 0 < n ^ 2 - t ^ 2) {a c : ℕ}
    (ha : 0 < a) (hc : 0 < c) (U : Finset (V × V)) (hs : ∀ x ∈ U, PairData n t x)
    (hi : ∀ x ∈ U, ∃ b, InFrame a c b x) : U.card ≤
      Int.gcd n t * (((n ^ 2 - t ^ 2).toNat.divisors.card * 2) * 27 ^ 3) := by
  have hg : (0 : ℤ) < Int.gcd n t := by
    have := Int.gcd_dvd_left n t
    by_contra! hz; have h0 : (Int.gcd n t : ℤ) = 0 := by omega
    rw [h0, zero_dvd_iff] at this; omega
  let R (j : ℕ) (x : V × V) := ∃ b, InFrame a c b x ∧ b * Int.gcd n t / c = (j : ℤ)
  apply le_trans (b := (range (Int.gcd n t)).card *
    (((n ^ 2 - t ^ 2).toNat.divisors.card * 2) * 27 ^ 3)) _
    (by rw [card_range])
  apply counting _ _ R
  · intro x hx
    obtain ⟨b, hb⟩ := hi x hx
    have hb0 := hb.1
    have hpos :=
      Int.ediv_nonneg (by positivity : 0 ≤ b * (Int.gcd n t : ℤ)) (by positivity : (0 : ℤ) ≤ c)
    have hl : b * Int.gcd n t / c < (Int.gcd n t : ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < c), mul_comm (Int.gcd n t : ℤ)]
      exact mul_lt_mul_of_pos_right hb.2.1 hg
    exact ⟨_, mem_range.mpr (show (b * Int.gcd n t / c).toNat < Int.gcd n t by omega),
      b, hb, (Int.toNat_of_nonneg hpos).symm⟩
  · intro j _ T hsub hR
    rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    obtain ⟨b, hb, he⟩ := hR x hx
    apply gram_bound hΔ ha hc b T (fun x hx => hs x (hsub hx))
    intro y hy
    obtain ⟨b', hb', he'⟩ := hR y hy
    obtain ⟨P, _, hp⟩ := hb.2.2
    obtain ⟨Q, _, hq⟩ := hb'.2.2
    have heq := bucket_inj ha hn (hp ▸ hs _ (hsub hx) : PairData n t (pack a c b P))
      (hq ▸ hs _ (hsub hy) : PairData n t (pack a c b' Q)) (he.trans he'.symm)
    rwa [heq]

-- The determinant n²−t² bounds the choices of indices and of the frame label.
-- Keep the gcd factor: it will be averaged over the possible inner products.
private lemma pair_bound (U : Finset (V × V)) {n t : ℤ} (hn : 0 < n)
    (hΔ : 0 < n ^ 2 - t ^ 2) (h : ∀ P ∈ U, PairData n t P) :
    U.card ≤ (n ^ 2 - t ^ 2).toNat.divisors.card ^ 3 * (2 * 27 ^ 3) * Int.gcd n t := by
  let D := (n ^ 2 - t ^ 2).toNat.divisors
  have he : (n ^ 2 - t ^ 2).toNat.divisors.card ^ 3 * (2 * 27 ^ 3) * Int.gcd n t =
      (D ×ˢ D).card * (Int.gcd n t * ((D.card * 2) * 27 ^ 3)) := by
    rw [card_product]; unfold D; ring
  rw [he]
  apply counting _ _ (fun j x => ∃ b, InFrame j.1 j.2 b x)
  · intro X hx
    obtain ⟨hx1, ht, hx2⟩ := h X hx
    obtain ⟨a, u, ha, hu, hau⟩ := primitive_split (hx1.symm ▸ hn : 0 < dot X.1 X.1)
    have hpos : 0 < dot (cross u X.2) (cross u X.2) := by
      have h' : 0 < dot (cross X.1 X.2) (cross X.1 X.2) := by
        rw [norm_cross, hx1, hx2, ht, ← sq]; exact hΔ
      rw [hau, show cross (mult a u) X.2 = mult a (cross u X.2) by
        ext <;> simp only [mult, cross] <;> ring, dot_mult, dot_mult'] at h'
      exact pos_of_mul_pos_right (pos_of_mul_pos_right h' (by positivity)) (by positivity)
    obtain ⟨c, b, w, hc, hb, hbc, huw, hy⟩ := primitive_second hu hpos
    have hm : X = pack a c b (u, w) := Prod.ext hau hy
    have hq := index_eq (hm ▸ h X hx : PairData n t (pack a c b (u, w)))
    have hh : a * c ∣ (n ^ 2 - t ^ 2).toNat := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.toNat_of_nonneg hΔ.le, Nat.cast_mul, ← hq, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hh' : (n ^ 2 - t ^ 2).toNat ≠ 0 := by omega
    exact ⟨(a, c), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_of_mul_right_dvd hh, hh'⟩,
      Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd hh, hh'⟩⟩, b, hb, hbc, (u, w), huw, hm⟩
  · intro j hj T hT hR
    obtain ⟨ha, hc⟩ := mem_product.mp hj
    exact same_index_bound hn hΔ (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hc)
      T (fun x hx => h x (hT hx)) hR

private lemma gcd_sum (n X : ℕ) (hn : 0 < n) :
    ∑ i ∈ Icc 1 X, n.gcd i ≤ n.divisors.card * X := by
  have hc : ∀ d ∈ n.divisors, ∑ i ∈ Icc 1 X, (if d ∣ i then d else 0) ≤ X := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hsub : (Icc 1 X).filter (fun i => d ∣ i) ⊆ (Icc 1 (X / d)).image (fun j => d * j) := by
      intro j hj
      obtain ⟨hj, u, rfl⟩ := mem_filter.mp hj
      rw [mem_Icc] at hj
      exact mem_image.mpr ⟨u, mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hj),
        (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hj.2)⟩, rfl⟩
    have hcard := (card_le_card hsub).trans card_image_le
    rw [← sum_filter, sum_const, smul_eq_mul]
    apply (Nat.mul_le_mul_right _ hcard).trans
    simpa using Nat.div_mul_le_self X d
  calc
    _ ≤ ∑ i ∈ Icc 1 X, ∑ d ∈ n.divisors, if d ∣ i then d else 0 := by
      apply sum_le_sum
      intro i _
      have hg : n.gcd i ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n i, hn.ne'⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right n i)] using
        single_le_sum (f := fun d => if d ∣ i then d else 0) (fun _ _ => Nat.zero_le _) hg
    _ ≤ _ := by rw [sum_comm, ← Nat.nsmul_eq_mul, ← sum_const]; exact sum_le_sum hc

private lemma dot_bounds {n : ℕ} {x y : V} (hx : x ∈ S n) (hy : y ∈ S n) :
    x = y ∨ y = mult (-1) x ∨ (-(n : ℤ) < dot x y ∧ dot x y < n) := by
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  have he : dot (minus x y) (minus x y) = 2 * ((n : ℤ) - dot x y) := by
    rw [dot_minus, dot_minus', dot_minus', h1, h2, dot_comm y x]; ring
  have hf : dot (plus x y) (plus x y) = 2 * ((n : ℤ) + dot x y) := by
    rw [dot_plus, dot_plus', dot_plus', h1, h2, dot_comm y x]; ring
  by_cases h : dot x y ≥ n
  · have hz :=
      dot_eq_zero (show dot (minus x y) (minus x y) = 0 by linarith [dot_nonneg (minus x y)])
    left; simpa [minus, Prod.ext_iff, sub_eq_zero] using hz
  by_cases h' : dot x y ≤ -(n : ℤ)
  · have hz := dot_eq_zero (show dot (plus x y) (plus x y) = 0 by linarith [dot_nonneg (plus x y)])
    right; left; simp [plus, Prod.ext_iff] at hz; simp [mult, Prod.ext_iff]; omega
  right; right; omega

private def level (n : ℕ) := 9 ^ (Nat.log 81 n)

private def slice (n j : ℕ) := ((S n) ×ˢ (S n)).filter fun w =>
    -(n : ℤ) < dot w.1 w.2 ∧ dot w.1 w.2 < n ∧ dot w.1 w.2 = n - (level n : ℤ) * j

private lemma energy_split (n : ℕ) :
    energy n ≤ 2 * (S n).card + ∑ j ∈ Icc 1 (2 * n / level n), (slice n j).card := by
  classical
  let A := (S n).image fun x => (x, x)
  let B := (S n).image fun x => (x, mult (-1) x)
  let T := Icc 1 (2 * n / level n)
  have h : (((S n) ×ˢ (S n)).filter (fun w => (9 : ℤ) ^ (Nat.log 81 n) ∣ (n : ℤ) - dot w.1 w.2)) ⊆
      (A ∪ B) ∪ T.biUnion (slice n) := by
    rintro ⟨x, y⟩ hw
    obtain ⟨hxy, j, hj⟩ := mem_filter.mp hw
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    rcases dot_bounds hx hy with h | h | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, hx, Prod.ext rfl h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x, hx, Prod.ext rfl h.symm⟩))
    have hl : 0 < level n := by unfold level; positivity
    have he : (n : ℤ) - dot x y = (level n : ℤ) * j := by simpa [level] using hj
    have hj0 : 0 < j :=
      pos_of_mul_pos_right ((he ▸ sub_pos.mpr h2) : 0 < (level n : ℤ) * j) (by positivity)
    have hle : j.toNat * level n ≤ 2 * n := by
      apply Int.ofNat_le.mp
      push_cast
      rw [Int.toNat_of_nonneg hj0.le, mul_comm, ← he]; linarith
    refine mem_union_right _ (mem_biUnion.mpr ⟨j.toNat, mem_Icc.mpr ⟨by omega,
      (Nat.le_div_iff_mul_le hl).mpr hle⟩, mem_filter.mpr ⟨hxy, h1, h2, ?_⟩⟩)
    rw [Int.toNat_of_nonneg hj0.le, ← he]; simp
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private lemma gcd_shift {n : ℕ} (hn : n % 3 = 2) (j : ℕ) :
    Int.gcd n ((n : ℤ) - (level n : ℤ) * j) ≤ n.gcd j := by
  let t := (n : ℤ) - (level n : ℤ) * j
  let d := Int.gcd n t
  have hd : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left n t)
  have hj : d ∣ level n * j := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, show (level n : ℤ) * j = n - t by unfold t; ring]
    exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hn3 : n.Coprime 3 :=
    (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)))
  have hcop : d.Coprime (level n) := (hn3.coprime_dvd_left hd).pow_right 2 |>.pow_right _
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n))
    (Nat.dvd_gcd hd (hcop.dvd_of_dvd_mul_left hj))

private lemma slice_le {n : ℕ} (hn : n % 3 = 2) (j : ℕ) {A ε : ℝ} (hε : 0 < ε)
    (hA : 0 < A) (hd : ∀ m : ℕ, (m.divisors.card : ℝ) ≤ A * (m : ℝ) ^ ε) :
    ((slice n j).card : ℝ) ≤ (A * ((n : ℝ) ^ 2) ^ ε) ^ 3 * (2 * 27 ^ 3) * (n.gcd j : ℝ) := by
  rcases (slice n j).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  let t := (n : ℤ) - (level n : ℤ) * j
  have ht : -(n : ℤ) < t ∧ t < n := by
    obtain ⟨_, ha, hb, hc⟩ := mem_filter.mp hx
    unfold t; rw [← hc]; exact ⟨ha, hb⟩
  have hΔ : 0 < (n : ℤ) ^ 2 - t ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have h1 := pair_bound (slice n j) (by omega : 0 < (n : ℤ)) hΔ (by
    intro P hP
    obtain ⟨hp, _, _, he⟩ := mem_filter.mp hP
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    exact ⟨(mem_filter.mp hu).2, he, (mem_filter.mp hv).2⟩)
  have h2 := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h2
  refine h2.trans ?_
  have h3 : (((n : ℤ) ^ 2 - t ^ 2).toNat : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h : ((n : ℤ) ^ 2 - t ^ 2).toNat ≤ n ^ 2 := by
      apply Int.ofNat_le.mp; rw [Int.toNat_of_nonneg hΔ.le]
      push_cast; nlinarith
    exact_mod_cast h
  have hv : (((n : ℤ) ^ 2 - t ^ 2).toNat.divisors.card : ℝ) ≤ A * ((n : ℝ) ^ 2) ^ ε :=
    (hd _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h3 hε.le) hA.le)
  have hg : (Int.gcd n t : ℝ) ≤ (n.gcd j : ℝ) := Nat.cast_le.mpr (gcd_shift hn j)
  gcongr; norm_num

private lemma level_le {n : ℕ} :
    (↑(2 * n / level n : ℕ) : ℝ) ≤ 18 * Real.sqrt n := by
  have h : n < (9 * level n) ^ 2 := by
    have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 81) n
    rw [pow_succ'] at hl
    rw [mul_pow, level, ← pow_mul, mul_comm (Nat.log 81 n) 2, pow_mul]
    exact hl
  have h1 : Real.sqrt n ≤ 9 * (level n : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by exact_mod_cast h.le⟩
  have h2 : (↑(2 * n / level n : ℕ) : ℝ) * level n ≤ 2 * (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2 * n) (level n)
  have hp : 0 < level n := by unfold level; positivity
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (level n : ℝ))).mp
  nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg n)]

-- Parallel pairs cost at most twice the sphere size. For the rest, sum the bound
-- at t = n − 9^k j. As 3 does not divide n, the gcd can be bounded by gcd(n,j).
private theorem close_pairs (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, n % 3 = 2 → (energy n : ℝ) ≤
      2 * (S n).card + C * Real.sqrt n * (n : ℝ) ^ ε := by
  let e := ε / 7
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A, hd⟩ := MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow he
  have hA : 0 < A := by have h := hd 1; norm_num at h; linarith
  refine ⟨A ^ 4 * (2 * 27 ^ 3) * 18, by positivity, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  let X := 2 * n / level n
  have hh := (Nat.cast_le (α := ℝ)).mpr (energy_split n)
  push_cast at hh
  refine hh.trans (add_le_add_right ?_ _)
  have hg : ∑ i ∈ Icc 1 X, (↑(n.gcd i) : ℝ) ≤ (n.divisors.card : ℝ) * X := by
    exact_mod_cast gcd_sum n X hn0
  have ht := hg.trans (mul_le_mul (hd n) (level_le (n := n)) (by positivity) (by positivity))
  refine (sum_le_sum (s := Icc 1 X) fun j _ => slice_le hn j he hA hd).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans (le_of_eq ?_)
  have hpow : ((n : ℝ) ^ 2) ^ e = ((n : ℝ) ^ e) ^ 2 := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(2 : ℕ) : ℝ),
      Real.rpow_mul_natCast (by positivity)]
  have hpow' : (n : ℝ) ^ ε = ((n : ℝ) ^ e) ^ 7 := by
    rw [← Real.rpow_mul_natCast (by positivity), show e * ↑(7 : ℕ) = ε by unfold e; push_cast; ring]
  rw [hpow, hpow']; ring

-- The four axes are the diagonals of a cube. The raw maps are three times the
-- corresponding half-turns. A word is legal at x if each turn stays integral, and
-- nb i w excludes immediate reversals, including a first step back along i.
private abbrev Dir := Fin 4

private def axis (i : Dir) : V :=
  ((1, if i.val < 2 then 1 else -1), if i.val % 2 = 0 then 1 else -1)

private def raw (i : Dir) (v : V) : V := minus (mult (2 * dot (axis i) v) (axis i)) (mult 3 v)

private def act : List Dir → V → V
  | [], x => x
  | i :: w, x => act w (raw i x)

private def step (i : Dir) (x : V) := minus (mult (2 * (dot (axis i) x / 3)) (axis i)) x

private def go : List Dir → V → V
  | [], x => x
  | i :: w, x => go w (step i x)

private def legal : List Dir → V → Prop
  | [], _ => True
  | i :: w, x => 3 ∣ dot (axis i) x ∧ legal w (step i x)

private def nb : Dir → List Dir → Prop
  | _, [] => True
  | i, j :: w => i ≠ j ∧ nb j w

private def last : Dir → List Dir → Dir
  | i, [] => i
  | _, j :: w => last j w

private lemma axis_sq (i : Dir) : dot (axis i) (axis i) = 3 := by fin_cases i <;> decide

private lemma axis_prime (i j : Dir) (h : i ≠ j) : ¬ (3 : ℤ) ∣ dot (axis i) (axis j) := by
  revert h i j; decide

private lemma raw_symm (i : Dir) (x y : V) : dot (raw i x) y = dot x (raw i y) := by
  rw [raw, raw, dot_minus, dot_mult, dot_mult, dot_minus', dot_mult',
    dot_mult', dot_comm x (axis i)]; ring

private lemma raw_dot (i : Dir) (x y : V) : dot (raw i x) (raw i y) = 9 * dot x y := by
  simp only [raw, dot_minus, dot_minus', dot_mult, dot_mult', dot_comm x (axis i), axis_sq]; ring

private lemma raw_mult (i : Dir) (a : ℤ) (x : V) : raw i (mult a x) = mult a (raw i x) := by
  rw [raw, raw, dot_mult']
  ext <;> simp only [mult, minus] <;> ring

private lemma raw_step {x : V} {i : Dir} (h : 3 ∣ dot (axis i) x) :
    raw i x = mult 3 (step i x) := by
  have he := Int.mul_ediv_cancel' h
  ext <;> simp only [raw, step, minus, mult]
  · linear_combination 2 * (axis i).1.1 * (-he)
  · linear_combination 2 * (axis i).1.2 * (-he)
  · linear_combination 2 * (axis i).2 * (-he)

private lemma norm_step {x : V} {i : Dir} (h : 3 ∣ dot (axis i) x) :
    dot (step i x) (step i x) = dot x x := by
  have he := raw_dot i x x
  rw [raw_step h, dot_mult, dot_mult'] at he; linarith

private lemma step_back {x : V} {i : Dir} (h : 3 ∣ dot (axis i) x) :
    dot (axis i) (step i x) = dot (axis i) x := by
  rw [step, dot_minus', dot_mult', axis_sq]; omega

private lemma act_append (u v : List Dir) (x : V) : act (u ++ v) x = act v (act u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append, act, ih]

private lemma nb_append (i : Dir) (u v : List Dir) : nb i (u ++ v) ↔ nb i u ∧ nb (last i u) v := by
  induction u generalizing i with
  | nil => simp [nb, last]
  | cons j u ih => simp only [List.cons_append, nb, last, ih, and_assoc]

private lemma last_append (i : Dir) (u v : List Dir) : last i (u ++ v) = last (last i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, last, ih]

private lemma legal_append (u v : List Dir) (x : V) :
    legal (u ++ v) x ↔ legal u x ∧ legal v (go u x) := by
  induction u generalizing x with
  | nil => simp [legal, go]
  | cons i u ih => simp only [List.cons_append, legal, go, ih, and_assoc]

private lemma go_dot {w : List Dir} {x : V} (h : legal w x) : dot (go w x) (go w x) = dot x x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact (ih h.2).trans (norm_step h.1)

private lemma act_mult (w : List Dir) (a : ℤ) (x : V) : act w (mult a x) = mult a (act w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [act, raw_mult, ih, act]

private lemma act_go {w : List Dir} {x : V} (h : legal w x) :
    act w x = mult (3 ^ w.length) (go w x) := by
  induction w generalizing x with
  | nil => simp [act, go, mult]
  | cons i w ih =>
    rw [act, raw_step h.1, act_mult, ih h.2, go, List.length_cons, pow_succ']
    ext <;> simp only [mult, mul_assoc]

private lemma act_symm (w : List Dir) (x y : V) : dot (act w x) y = dot x (act w.reverse y) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [act, ih, raw_symm, List.reverse_cons, act_append, act, act]

private lemma act_dot (w : List Dir) (x y : V) :
    dot (act w x) (act w y) = 9 ^ w.length * dot x y := by
  induction w generalizing x y with
  | nil => simp [act]
  | cons i w ih => rw [act, act, ih, raw_dot, List.length_cons, pow_succ, mul_assoc]

private def Cong (m : ℤ) (x y : V) := ∀ z : V, dot x z ≡ dot y z [ZMOD m]

private lemma Cong.symm {m : ℤ} {x y : V} (h : Cong m x y) : Cong m y x := fun z => (h z).symm

private lemma Cong.trans {m : ℤ} {x y z : V} (h : Cong m x y) (h' : Cong m y z) : Cong m x z :=
  fun w => (h w).trans (h' w)

private lemma Cong.act {m : ℤ} {x y : V} (h : Cong m x y) (w : List Dir) :
    Cong m (act w x) (act w y) := by
  intro z; rw [act_symm, act_symm]; exact h _

private lemma cong_iff (m : ℤ) (x y : V) : Cong m x y ↔
    x.1.1 ≡ y.1.1 [ZMOD m] ∧ x.1.2 ≡ y.1.2 [ZMOD m] ∧ x.2 ≡ y.2 [ZMOD m] := by
  constructor
  · intro h
    exact ⟨by simpa [dot] using h ((1, 0), 0), by simpa [dot] using h ((0, 1), 0),
      by simpa [dot] using h ((0, 0), 1)⟩
  · rintro ⟨h1, h2, h3⟩ z
    exact ((h1.mul_right _).add (h2.mul_right _)).add (h3.mul_right _)

private def residue (m : ℕ) (v : V) : ZMod m × ZMod m × ZMod m :=
  (v.1.1, v.1.2, v.2)

private lemma residue_iff (m : ℕ) (x y : V) : residue m x = residue m y ↔ Cong m x y := by
  simp only [residue, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff, cong_iff]

private lemma cancel_cong {m a b c : ℤ} (ha : IsCoprime m a)
    (h : a * b ≡ a * c [ZMOD m]) : b ≡ c [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← mul_sub] at h
  exact Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h)

private lemma cop3 {a : ℤ} (h : ¬ 3 ∣ a) : IsCoprime (3 : ℤ) a := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  exact fun hh => h (Int.natCast_dvd.mpr hh)

-- Propagate the first basis vector backwards through the word. Modulo 3 a raw map
-- has image in its own axis, and distinct axes are not orthogonal modulo 3.
private lemma ray_prim {i : Dir} {w : List Dir} (hw : nb i w) :
    let r := act w.reverse ((1, 0), 0)
    ¬ 3 ∣ r.1.1 ∧ ¬ 3 ∣ dot (axis i) r := by
  induction w generalizing i with
  | nil => simp [act, axis, dot]
  | cons j w ih =>
    obtain ⟨_, h⟩ := ih hw.2
    simp only [List.reverse_cons, act_append, act]
    let v := act w.reverse ((1, 0), 0)
    have hd : ¬ 3 ∣ dot (axis j) v := h
    have hu := axis_prime i j hw.1
    change ¬ 3 ∣ (raw j v).1.1 ∧ ¬ 3 ∣ dot (axis i) (raw j v)
    constructor
    · change ¬ 3 ∣ 2 * dot (axis j) v * 1 - 3 * v.1.1; omega
    · rw [raw, dot_minus', dot_mult', dot_mult']
      intro h'
      apply (show ¬ 3 ∣ dot (axis j) v * dot (axis i) (axis j) by
        intro ht
        exact hu ((cop3 hd).dvd_of_dvd_mul_left ht))
      rw [mul_assoc] at h'; omega

private lemma ray_det (r x y : V) (k : ℕ) (hr : ¬ 3 ∣ r.1.1)
    (hn : (3 : ℤ) ^ k ∣ dot r r) (hx : (3 : ℤ) ^ k ∣ dot r x) (hy : (3 : ℤ) ^ k ∣ dot r y) :
    (3 : ℤ) ^ k ∣ dot x x * dot y y - dot x y ^ 2 := by
  rw [← norm_cross]
  let z := cross x y
  have h2 : z.1.2 * r.1.1 ≡ z.1.1 * r.1.2 [ZMOD (3 : ℤ) ^ k] := by
    rw [Int.modEq_iff_dvd, show z.1.1 * r.1.2 - z.1.2 * r.1.1 =
        y.2 * dot r x - x.2 * dot r y by simp only [z, cross, dot]; ring]
    exact dvd_sub (hx.mul_left _) (hy.mul_left _)
  have h3 : z.2 * r.1.1 ≡ z.1.1 * r.2 [ZMOD (3 : ℤ) ^ k] := by
    rw [Int.modEq_iff_dvd, show z.1.1 * r.2 - z.2 * r.1.1 =
        x.1.2 * dot r y - y.1.2 * dot r x by simp only [z, cross, dot]; ring]
    exact dvd_sub (hy.mul_left _) (hx.mul_left _)
  have hd := (((Int.ModEq.refl (z.1.1 * r.1.1)).pow 2).add (h2.pow 2)).add (h3.pow 2)
  have ht : dot z z * r.1.1 ^ 2 ≡ z.1.1 ^ 2 * dot r r [ZMOD (3 : ℤ) ^ k] := by
    simp only [dot_self, mul_add, add_mul, ← mul_pow]
    exact hd
  exact ((cop3 hr).pow_left.pow_right).dvd_of_dvd_mul_right
    (ht.dvd_iff.mpr (hn.mul_left _))

-- The ray is isotropic modulo 3^length and both starting points are orthogonal to it.
-- Thus the Gram determinant vanishes there. Congruence modulo 3 selects the sign.
private lemma shadow {n : ℕ} {x y : V} (hn : n % 3 = 2) (hx : dot x x = n) (hy : dot y y = n)
    {i : Dir} {w : List Dir} (hw : nb i w) (hl : legal w x) (hl' : legal w y)
    (hc : Cong 3 x y) : (3 : ℤ) ^ w.length ∣ (n : ℤ) - dot x y := by
  let r := act w.reverse ((1, 0), 0)
  have h (v : V) (hv : legal w v) : (3 : ℤ) ^ w.length ∣ dot r v := by
    unfold r
    rw [act_symm, List.reverse_reverse, act_go hv, dot_mult']; exact dvd_mul_right _ _
  have hr : (3 : ℤ) ^ w.length ∣ dot r r := by
    unfold r; rw [act_dot, List.length_reverse, show (9 : ℤ) = 3 * 3 by norm_num, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd := ray_det r x y w.length (ray_prim hw).1 hr (h x hl) (h y hl')
  rw [hx, hy, ← sq, sq_sub_sq] at hd
  have h' := hc x
  rw [hx, dot_comm y x] at h'
  have hs : ¬ 3 ∣ (n : ℤ) + dot x y := by unfold Int.ModEq at h'; omega
  exact (cop3 hs).pow_left.dvd_of_dvd_mul_left hd

private def diff : V := ((1, -1), 0)

-- These three words are certificates for a translation modulo p². After scaling by
-- 3^length, the transpose fixes d and sends diff to diff+d. The last condition lets
-- us choose a preceding turn to make the step size invertible modulo p.
private def Shear (p : ℕ) (d : V) (w : List Dir) : Prop :=
  Cong ((p : ℤ) ^ 2) (act w.reverse diff) (mult (3 ^ w.length) (plus diff d)) ∧
  Cong ((p : ℤ) ^ 2) (act w.reverse d) (mult (3 ^ w.length) d) ∧
  IsCoprime (p : ℤ) (dot d (cross (raw 0 d) (raw 2 d)))

private lemma shear11 : Shear 11 ((1, 1), 19) [0, 2, 0, 1, 0, 3, 0, 1, 0, 1, 3, 0, 3] := by
  rw [Shear, cong_iff, cong_iff, Int.isCoprime_iff_gcd_eq_one]
  decide +kernel

private lemma shear17 : Shear 17 ((1, 1), 24) [0, 3, 2, 0, 2, 0, 2, 3, 0, 1, 3, 2, 3, 0, 2, 1] := by
  rw [Shear, cong_iff, cong_iff, Int.isCoprime_iff_gcd_eq_one]
  decide +kernel

private lemma shear19 : Shear 19 ((1, 1), 63) [0, 1, 2, 1, 3, 1, 0, 3, 0, 3, 2, 1, 3, 0, 3, 2] := by
  rw [Shear, cong_iff, cong_iff, Int.isCoprime_iff_gcd_eq_one]
  decide +kernel

private def block : ℕ → List Dir → List Dir
  | 0, _ => []
  | n + 1, w => block n w ++ w

private lemma block_add (n m : ℕ) (w : List Dir) : block (n + m) w = block n w ++ block m w := by
  induction m with
  | zero => simp [block]
  | succ m ih => rw [← Nat.add_assoc, block, ih, List.append_assoc, block]

private lemma shear_iter {p : ℕ} {w : List Dir} {d : V} (h : Shear p d w) (n : ℕ) (x : V) :
    let y := act (block n w) x
    let a := (3 : ℤ) ^ w.length
    dot diff y ≡ a ^ n * (dot diff x + n * dot d x) [ZMOD (p : ℤ) ^ 2] ∧
      dot d y ≡ a ^ n * dot d x [ZMOD (p : ℤ) ^ 2] := by
  dsimp only
  induction n with
  | zero => simp [block, act]
  | succ n ih =>
    rw [block, act_append, pow_succ' ((3 : ℤ) ^ w.length) n, Nat.cast_succ]
    let y := act (block n w) x
    have h1 := h.1 y
    have h2 := h.2.1 y
    rw [act_symm, List.reverse_reverse, dot_mult, dot_plus] at h1
    rw [act_symm, List.reverse_reverse, dot_mult] at h2
    constructor
    · refine h1.trans (((ih.1.add ih.2).mul_left _).trans ?_)
      unfold Int.ModEq; congr 1; ring
    · refine h2.trans ((ih.2.mul_left _).trans ?_)
      unfold Int.ModEq; congr 1; ring

private lemma steer_unit {p : ℕ} {w : List Dir} {d : V} (h : Shear p d w) (hp : 0 < p)
    (x : V) (hd : IsCoprime (p : ℤ) (dot d x)) :
    ∃ u : List Dir, (p : ℤ) ^ 2 ∣ dot diff (act u x) := by
  let m := (p : ℤ) ^ 2
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨s, t, H⟩ := (hd.pow_left : IsCoprime m (dot d x))
  let r := -t * dot diff x
  have he : m ∣ dot diff x + r * dot d x := by
    refine ⟨s * dot diff x, ?_⟩
    unfold r; linear_combination -dot diff x * H
  let n := (r % m).toNat
  have hn : (n : ℤ) ≡ r [ZMOD m] := by
    unfold n; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact Int.mod_modEq _ _
  have ht := (Int.ModEq.refl (dot diff x)).add (hn.mul_right (dot d x))
  exact ⟨block n w, (shear_iter h n x).1.dvd_iff.mpr ((ht.dvd_iff.mpr he).mul_left _)⟩

private lemma span_primitive {p : ℕ} {w : List Dir} {d : V} (h : Shear p d w)
    (x : V) (hx : ¬ ∃ y, x = mult p y) : ∃ u : List Dir, ¬ (p : ℤ) ∣ dot d (act u x) := by
  by_contra! H
  have ha := H []
  have hb := H [0]
  have hc := H [2]
  simp only [act] at ha hb hc
  rw [← raw_symm] at hb hc
  let e := raw 0 d
  let f := raw 2 d
  have he : mult (dot d (cross e f)) x = plus (plus (mult (dot d x) (cross e f))
      (mult (dot e x) (cross f d))) (mult (dot f x) (cross d e)) := by
    ext <;> simp only [dot, cross, plus, mult] <;> ring
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  obtain ⟨c, hc'⟩ := hc
  change dot e x = _ at hb'
  change dot f x = _ at hc'
  rw [ha', hb', hc'] at he
  let y := plus (plus (mult a (cross e f)) (mult b (cross f d))) (mult c (cross d e))
  have he' : mult (dot d (cross e f)) x = mult p y := by
    rw [he]; ext <;> simp only [y, mult, plus] <;> ring
  obtain ⟨s, t, hst⟩ := h.2.2
  change s * (p : ℤ) + t * dot d (cross e f) = 1 at hst
  apply hx
  refine ⟨plus (mult s x) (mult t y), ?_⟩
  have ht : x = plus (mult (s * p) x) (mult t (mult (dot d (cross e f)) x)) := by
    ext <;> simp only [plus, mult]
    · linear_combination -x.1.1 * hst
    · linear_combination -x.1.2 * hst
    · linear_combination -x.2 * hst
  rw [he'] at ht
  exact ht.trans (by ext <;> simp only [mult, plus] <;> ring)

private lemma steer_prim {p : ℕ} {w : List Dir} {d : V} (h : Shear p d w)
    (hp : p.Prime) (x : V) (hx : ¬ ∃ y, x = mult p y) :
    ∃ u : List Dir, (p : ℤ) ^ 2 ∣ dot diff (act u x) := by
  obtain ⟨u, hu⟩ := span_primitive h x hx
  have hcop : IsCoprime (p : ℤ) (dot d (act u x)) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
    exact fun hh => hu (Int.natCast_dvd.mpr hh)
  obtain ⟨v, hv⟩ := steer_unit h hp.pos _ hcop
  exact ⟨u++v, by rwa [act_append]⟩

private lemma steer_prime {p : ℕ} {w : List Dir} {d : V} (h : Shear p d w)
    (hp : p.Prime) (x : V) : ∃ u : List Dir, (p : ℤ) ^ 2 ∣ dot diff (act u x) := by
  by_cases hx : ∃ y, x = mult p y
  · obtain ⟨y, rfl⟩ := hx
    by_cases hy : ∃ z, y = mult p z
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨[], by rw [act, dot_mult', dot_mult', ← mul_assoc, ← sq]; exact dvd_mul_right _ _⟩
    obtain ⟨u, hu⟩ := steer_prim h hp y hy
    exact ⟨u, by rw [act_mult, dot_mult']; exact hu.mul_left _⟩
  exact steer_prim h hp x hx

private lemma steer {p : ℕ} (hp : Allowed p) (x : V) :
    ∃ u : List Dir, (↑(p ^ 2 : ℕ) : ℤ) ∣ dot diff (act u x) := by
  rw [Nat.cast_pow]
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨[], by simp⟩
  · exact steer_prime shear11 (by decide) x
  · exact steer_prime shear17 (by decide) x
  · exact steer_prime shear19 (by decide) x

private lemma coprime_allowed {p : ℕ} (hp : Allowed p) :
    0 < p ^ 2 ∧ IsCoprime (↑(p ^ 2 : ℕ) : ℤ) (3 : ℤ) ∧ IsCoprime (↑(p ^ 2 : ℕ) : ℤ) (6 : ℤ) := by
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [Int.isCoprime_iff_gcd_eq_one] <;> decide

private lemma Cong.go {m : ℤ} {x y : V} (h : Cong m x y) (hm : IsCoprime m 3)
    {w : List Dir} (hx : legal w x) (hy : legal w y) : Cong m (go w x) (go w y) := by
  intro v
  have h' := h.act w v
  rw [act_go hx, act_go hy, dot_mult, dot_mult] at h'
  exact cancel_cong hm.pow_right h'

private lemma cancel_act {m : ℤ} {x y : V} (hm : IsCoprime m 3)
    (w : List Dir) (h : Cong m (act w x) (act w y)) : Cong m x y := by
  intro v
  have h' := h (act w v)
  rw [act_dot, act_dot] at h'
  exact cancel_cong (show IsCoprime m 9 from hm.pow_right (n := 2)).pow_right h'

-- The raw actions are invertible modulo p². Repeating any word eventually returns
-- to the starting residue, so we can insert a connecting word between repeated letters.
private lemma cycle_exists {m : ℕ} (hm : 0 < m) (hc : IsCoprime (m : ℤ) 3)
    (w : List Dir) (x : V) : ∃ n : ℕ, Cong m (act (block (n + 1) w) x) x := by
  have : NeZero m := ⟨hm.ne'⟩
  let f (k : ℕ) := residue m (act (block k w) x)
  have H {a b : ℕ} (hle : a < b) (he : f a = f b) :
    ∃ n : ℕ, Cong m (act (block (n + 1) w) x) x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show a + 1 + n = n + 1 + a by omega] at he
    unfold f at he
    rw [block_add (n + 1) a, act_append, residue_iff] at he
    exact ⟨n, cancel_act hc (block a w) he.symm⟩
  obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases hne.lt_or_gt with h | h
  · exact H h he
  · exact H h he.symm

private lemma block_pair {i j k : Dir} (hij : i ≠ j) (hjk : j ≠ k) (n : ℕ) :
    nb i (block (n + 1) [j, k]) ∧ last i (block (n + 1) [j, k]) = k := by
  induction n with
  | zero => simpa [block, nb, last] using And.intro hij hjk
  | succ n ih =>
    rw [block, nb_append, last_append, ih.2]
    exact ⟨⟨ih.1, hjk.symm, hjk, trivial⟩, rfl⟩

private lemma next_dirs (i j : Dir) : ∃ a b : Dir, i ≠ a ∧ a ≠ b ∧ b ≠ j := by
  revert i j; decide

private lemma connector {m : ℕ} (hm : 0 < m) (hc : IsCoprime (m : ℤ) 3)
    (i j : Dir) (x : V) :
    ∃ w : List Dir, nb i w ∧ last i w ≠ j ∧ Cong m (act w x) x := by
  obtain ⟨a, b, h1, h2, h3⟩ := next_dirs i j
  obtain ⟨n, hn⟩ := cycle_exists hm hc [a, b] x
  exact ⟨_, (block_pair h1 h2 n).1, by rw [(block_pair h1 h2 n).2]; exact h3, hn⟩

private lemma pad {m : ℕ} (hm : 0 < m) (hc : IsCoprime (m : ℤ) 3) (w : List Dir)
    (i j : Dir) (x : V) :
    ∃ u : List Dir, nb i u ∧ last i u ≠ j ∧ Cong m (act u x) (act w x) := by
  induction w generalizing i x with
  | nil => exact connector hm hc i j x
  | cons a w ih =>
    obtain ⟨t, ht, ht', hr⟩ := connector hm hc i a x
    obtain ⟨u, hu, hu', hs⟩ := ih a (raw a x)
    refine ⟨t ++ a::u, (nb_append _ _ _).mpr ⟨ht, ht', hu⟩, ?_, ?_⟩
    · rw [last_append]; exact hu'
    · rw [act_append]; exact (hr.act (a::u)).trans hs

private lemma force {p : ℕ} (hp : Allowed p) (i : Dir) (x : V) :
    ∃ u : List Dir, u ≠ [] ∧ nb i (u ++ [3]) ∧ last i u = 2 ∧
      (↑(p ^ 2 : ℕ) : ℤ) ∣ dot diff (act u x) := by
  obtain ⟨hm, hc, _⟩ := coprime_allowed hp
  obtain ⟨v, hv⟩ := steer hp x
  obtain ⟨w, hw, hw', hh⟩ := pad hm hc v i 3 x
  obtain ⟨n, hn⟩ := cycle_exists hm hc [3, 2] (act w x)
  have h1 := block_pair hw' (by decide : (3 : Dir) ≠ 2) n
  let u := w ++ block (n + 1) [3, 2]
  have h2 : last i u = 2 := by unfold u; rw [last_append, h1.2]
  refine ⟨u, by simp [u, block], (nb_append _ _ _).mpr ⟨
      (nb_append _ _ _).mpr ⟨hw, h1.1⟩, by rw [h2]; simp [nb]⟩, h2, ?_⟩
  unfold u; rw [act_append, dot_comm]
  exact ((hn.trans hh diff).dvd_iff).mpr (by rwa [dot_comm])

private def Oriented (x : V) := 4 ∣ x.1.1 + x.1.2 ∧ 4 ∣ x.2

private lemma oriented_step {x : V} {i : Dir} (h : Oriented x) (hi : 3 ∣ dot (axis i) x) :
    Oriented (step i x) := by
  fin_cases i <;> norm_num [Oriented, axis, step, dot, minus, mult] at h hi ⊢ <;> omega

private lemma oriented_go {w : List Dir} {x : V} (h : Oriented x) (hl : legal w x) :
    Oriented (go w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons i w ih => exact ih (oriented_step h hl.1) hl.2

private lemma last_ok {w : List Dir} {i : Dir} {x : V} (hne : w ≠ []) (h : legal w x) :
    3 ∣ dot (axis (last i w)) (go w x) := by
  induction w generalizing i x with
  | nil => contradiction
  | cons j w ih =>
    by_cases hw : w = []
    · subst w; rw [last, last, go, go, step_back h.1]; exact h.1
    exact ih hw h.2

-- Append a turn from axis 2 to axis 3 when the first two coordinates agree modulo
-- p². If the whole word is legal they agree modulo 3 there as well, giving a hit.
private lemma impossible {p : ℕ} (hp : Allowed p) (i : Dir) (x : V) :
    ∃ w : List Dir, nb i w ∧ ∀ (n : ℕ), ¬ Hit p n → ∀ y, Cong (↑(p ^ 2 : ℕ) : ℤ) x y →
      Oriented y → dot y y = n → ¬ legal w y := by
  obtain ⟨u, hu0, hnb, hu, hv⟩ := force hp i x
  refine ⟨u++[3], hnb, fun n hn y hc ho hy hl => ?_⟩
  obtain ⟨hl1, hl2⟩ := (legal_append _ _ _).mp hl
  have h2 := last_ok (i := i) hu0 hl1
  rw [hu] at h2
  have h3 : 3 ∣ dot (axis 3) (go u y) := hl2.1
  have hor := oriented_go ho hl1
  have hd := hc.act u diff
  rw [dot_comm] at hv
  have hdiv := hd.dvd_iff.mp hv
  rw [act_go hl1, dot_mult] at hdiv
  obtain ⟨_, hc3, hc6⟩ := coprime_allowed hp
  have h5 := hc3.pow_right.dvd_of_dvd_mul_left hdiv
  have he := (go_dot hl1).trans hy
  generalize go u y = z at h2 h3 hor h5 he
  apply hn
  refine ⟨z.1.1, z.1.2, z.2, by rw [← dot_self]; exact he, hor.1, hor.2, ?_⟩
  rw [← Nat.cast_pow]
  apply hc6.symm.mul_dvd
  · norm_num [axis, dot, Oriented] at h2 h3 hor; omega
  · simpa [diff, dot, sub_eq_add_neg] using h5

private lemma pick (i : Dir) (v : V) (h : dot v v % 3 = 2) :
    ∃ j : Dir, i ≠ j ∧ 3 ∣ dot (axis j) v := by
  have H : ∀ x y z : Fin 3,
      (dot ((x.val, y.val), z.val) ((x.val, y.val), z.val)) % 3 = 2 →
      ∀ i : Dir, ∃ j : Dir, i ≠ j ∧ 3 ∣ dot (axis j) ((x.val, y.val), z.val) := by decide +kernel
  let u (a : ℤ) : Fin 3 := ⟨(a % 3).toNat, by omega⟩
  let w : V := (((u v.1.1).val, (u v.1.2).val), (u v.2).val)
  have hc : Cong 3 v w := by
    rw [cong_iff]
    simp only [Int.ModEq, w, u]; omega
  have hd : dot w w % 3 = 2 := by
    have he := (hc v).trans ((dot_comm w v) ▸ hc w : dot w v ≡ dot w w [ZMOD 3])
    exact (Int.ModEq.eq he).symm.trans h
  obtain ⟨j, hj, hv⟩ := H _ _ _ hd i
  refine ⟨j, hj, ?_⟩
  rw [dot_comm]
  exact (hc _).dvd_iff.mpr (by rw [dot_comm]; exact hv)

private lemma can_walk (k : ℕ) (i : Dir) (v : V) (h : dot v v % 3 = 2) :
    ∃ w : List Dir, w.length = k ∧ nb i w ∧ legal w v := by
  induction k generalizing v i with
  | zero => exact ⟨[], rfl, trivial, trivial⟩
  | succ k ih =>
    obtain ⟨j, hj, hd⟩ := pick i v h
    obtain ⟨w, hw, hw', hl⟩ := ih j (step j v) (by rwa [norm_step hd])
    exact ⟨j::w, by simp [hw], ⟨hj, hw'⟩, hd, hl⟩

private def lang : ℕ → Dir → Finset (List Dir)
  | 0, _ => {[]}
  | k + 1, i => ((univ : Finset Dir).erase i).biUnion (fun j => (lang k j).image (j :: ·))

private lemma mem_lang {k : ℕ} {i : Dir} {w : List Dir} : w ∈ lang k i ↔ w.length = k ∧ nb i w := by
  induction k generalizing i w with
  | zero => cases w <;> simp [lang, nb]
  | succ k ih =>
    cases w with
    | nil => simp [lang]
    | cons j w =>
      simp only [lang, mem_biUnion, mem_image, mem_erase, mem_univ, and_true, ih, List.cons.injEq,
        nb, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨l, hl, u, ⟨hl1, hl2⟩, rfl, rfl⟩; exact ⟨hl1, Ne.symm hl, hl2⟩
      · rintro ⟨e, hj, h⟩; exact ⟨j, Ne.symm hj, w, ⟨e, h⟩, rfl, rfl⟩

private lemma lang_card (k : ℕ) (i : Dir) : (lang k i).card = 3 ^ k := by
  induction k generalizing i with
  | zero => simp [lang]
  | succ k ih =>
    rw [lang, card_biUnion]
    · have h (j : Dir) : ((lang k j).image (j :: ·)).card = 3 ^ k := by
        rw [card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2), ih]
      simp only [h, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        Dir, Fintype.card_fin, pow_succ']
    · intro a _ b _ hab
      apply disjoint_left.mpr
      rintro w ha hb
      obtain ⟨v, _, rfl⟩ := mem_image.mp ha
      obtain ⟨u, _, he⟩ := mem_image.mp hb
      exact hab (List.cons.inj he).1.symm

private lemma extend_word {k : ℕ} {i : Dir} {w : List Dir} (hw : nb i w) (hk : w.length ≤ k) :
    ∃ t, w ++ t ∈ lang k i := by
  have h : (lang (k - w.length) (last i w)).Nonempty := card_pos.mp (by rw [lang_card]; positivity)
  obtain ⟨t, ht⟩ := h
  rw [mem_lang] at ht
  exact ⟨t, mem_lang.mpr ⟨by rw [List.length_append, ht.1]; omega,
    (nb_append _ _ _).mpr ⟨hw, ht.2⟩⟩⟩

private def Avoid (p k : ℕ) : Prop := ∀ (i : Dir) (x : V),
    ∃ w : List Dir, w ∈ lang k i ∧ ∀ (n : ℕ), ¬ Hit p n → ∀ y, Cong (↑(p ^ 2 : ℕ) : ℤ) x y →
      Oriented y → dot y y = n → ¬ legal w y

private lemma avoid_one {p : ℕ} (hp : Allowed p) : ∃ K : ℕ, ∀ k ≥ K, Avoid p k := by
  classical
  let m := p ^ 2
  have : NeZero m := ⟨(coprime_allowed hp).1.ne'⟩
  let R := ZMod m × ZMod m × ZMod m
  let lift (r : R) : V := ((r.1.val, r.2.1.val), r.2.2.val)
  choose w hw hbad using fun a : Dir × R => impossible hp a.1 (lift a.2)
  refine ⟨univ.sup (fun a => (w a).length), fun k hk i x => ?_⟩
  let a := (i, residue m x)
  have hle : (w a).length ≤ k := (le_sup (f := fun a => (w a).length) (mem_univ a)).trans hk
  obtain ⟨t, ht⟩ := extend_word (hw a) hle
  have hc : Cong m (lift a.2) x := by
    rw [← residue_iff]
    simp [a, lift, residue]
  refine ⟨_, ht, fun n hn y hy ho hq hl => ?_⟩
  exact hbad a n hn y (hc.trans hy) ho hq ((legal_append _ _ _).mp hl).1

private lemma uniform_avoid : ∃ k : ℕ, 0 < k ∧ ∀ p : ℕ, Allowed p → Avoid p k := by
  obtain ⟨a, ha⟩ := avoid_one (p:=1) (by unfold Allowed; decide)
  obtain ⟨b, hb⟩ := avoid_one (p:=11) (by unfold Allowed; decide)
  obtain ⟨c, hc⟩ := avoid_one (p:=17) (by unfold Allowed; decide)
  obtain ⟨d, hd⟩ := avoid_one (p:=19) (by unfold Allowed; decide)
  refine ⟨a + b + c + d + 1, by omega, ?_⟩
  rintro p (rfl | rfl | rfl | rfl)
  · exact ha _ (by omega)
  · exact hb _ (by omega)
  · exact hc _ (by omega)
  · exact hd _ (by omega)

private def Realized (n p : ℕ) (x : V) (w : List Dir) : Prop :=
  ∃ y, Cong (↑(p ^ 2 : ℕ) : ℤ) x y ∧ Oriented y ∧ dot y y = n ∧ legal w y

private lemma tail_realized {n p : ℕ} (hp : Allowed p) {x : V} {u : List Dir}
    (hu : Realized n p x u) : ∃ z, ∀ v : List Dir, Realized n p x (u ++ v) → Realized n p z v := by
  obtain ⟨y, hxy, _, _, hy⟩ := hu
  refine ⟨go u y, ?_⟩
  rintro v ⟨t, hxt, ht, hq, h⟩
  obtain ⟨hl1, hl2⟩ := (legal_append _ _ _).mp h
  exact ⟨go u t, (hxy.symm.trans hxt).go (coprime_allowed hp).2.1 hy hl1,
    oriented_go ht hl1, (go_dot hl1).trans hq, hl2⟩

-- A missing hit rules out at least one of the 3^k possible blocks for every initial
-- residue and incoming direction. After a common prefix, the new residue is still fixed.
private lemma entropy {n p k : ℕ} (hp : Allowed p) (hn : ¬ Hit p n) (ha : Avoid p k)
    (b : ℕ) (i : Dir) (x : V) (U : Finset (List Dir))
    (h : ∀ w ∈ U, w ∈ lang (b * k) i ∧ Realized n p x w) : U.card ≤ (3 ^ k - 1) ^ b := by
  induction b generalizing x i U with
  | zero =>
    have hs : U ⊆ lang (0 * k) i := fun w hw => (h w hw).1
    simpa [lang_card] using card_le_card hs
  | succ b ih =>
    obtain ⟨w₀, hw₀, hbad⟩ := ha i x
    rw [pow_succ']
    conv_rhs => lhs; rw [← lang_card k i, ← card_erase_of_mem hw₀]
    apply counting U ((lang k i).erase w₀) (fun u w => ∃ v, w = u ++ v)
    · intro w hw
      obtain ⟨hl, y, hy, ho, he, hleg⟩ := h w hw
      rw [mem_lang, Nat.succ_mul] at hl
      have hlen : (w.take k).length = k := by rw [List.length_take]; omega
      have hnb := (nb_append i (w.take k) (w.drop k)).mp (by simpa using hl.2)
      have hleg' := (legal_append (w.take k) (w.drop k) y).mp (by simpa using hleg)
      refine ⟨w.take k, mem_erase.mpr ⟨?_, mem_lang.mpr ⟨hlen, hnb.1⟩⟩,
        w.drop k, (List.take_append_drop k w).symm⟩
      intro e
      exact hbad n hn y hy ho he (e ▸ hleg'.1)
    · intro u hu T hs hT
      have hlen := (mem_lang.mp (mem_erase.mp hu).2).1
      rcases T.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
      · simp [h0]
      have hpre : Realized n p x u := by
        obtain ⟨v, rfl⟩ := hT _ ht
        obtain ⟨y, hy, ho, hq, hl⟩ := (h _ (hs ht)).2
        exact ⟨y, hy, ho, hq, ((legal_append _ _ _).mp hl).1⟩
      obtain ⟨z, hz⟩ := tail_realized hp hpre
      have H : ∀ w ∈ T, w = u ++ w.drop k := by
        intro w hw
        obtain ⟨v, rfl⟩ := hT _ hw
        simp [← hlen]
      have hc : T.card ≤ (T.image (List.drop k)).card := by
        rw [card_image_of_injOn]
        intro v hv w hw he
        exact (H v hv).trans ((congrArg (u ++ ·) he).trans (H w hw).symm)
      apply hc.trans
      apply ih (last i u) z
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have h' := h _ (hs hw)
      rw [H w hw, mem_lang, List.length_append, hlen, Nat.succ_mul, nb_append] at h'
      exact ⟨mem_lang.mpr ⟨by omega, h'.1.2.2⟩, hz _ h'.2⟩

private lemma cauchy {α β : Type} (A : Finset α) (f : α → β) [DecidableEq β]
    (B : Finset (α × α)) (h : ∀ x ∈ A, ∀ y ∈ A, f x = f y → (x, y) ∈ B) :
    A.card ^ 2 ≤ (A.image f).card * B.card := by
  classical
  let F (b : β) := A.filter (fun x => f x = b)
  have hf : ∑ b ∈ A.image f, (F b).card = A.card := by
    exact card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_image_of_mem f hx) |>.symm
  have ht : ∑ b ∈ A.image f, (F b).card ^ 2 ≤ B.card := by
    let P (b : β) := F b ×ˢ F b
    have hs : (A.image f).biUnion P ⊆ B := by
      intro v hv
      obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv
      obtain ⟨hx, hy⟩ := mem_product.mp hb
      obtain ⟨hx, e⟩ := mem_filter.mp hx
      obtain ⟨hy, e'⟩ := mem_filter.mp hy
      exact h _ hx _ hy (e.trans e'.symm)
    have hb := card_le_card hs
    rw [card_biUnion] at hb
    · simpa only [P, card_product, sq] using hb
    · intro u _ v _ huv
      apply disjoint_left.mpr
      intro t h1 h2
      exact huv ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans
        (mem_filter.mp (mem_product.mp h2).1).2)
  have hi := Finset.sum_mul_sq_le_sq_mul_sq (A.image f) (fun _ => (1 : ℕ)) (fun b => (F b).card)
  simp only [one_mul, hf, one_pow, sum_const, smul_eq_mul, mul_one] at hi
  exact hi.trans (Nat.mul_le_mul_left _ ht)

-- Choose one word per point. Equal words give pairs counted by the energy, whereas
-- the absence of a hit gives a strict saving in the number of available words.
private lemma one_residue {n p k : ℕ} (h3 : n % 3 = 2) (hp : Allowed p)
    (hn : ¬ Hit p n) (ha : Avoid p k) {b : ℕ} (hb : 2 * Nat.log 81 n ≤ b * k)
    (A : Finset V) (hs : A ⊆ S n) (ho : ∀ v ∈ A, Oriented v)
    (hc : ∀ v ∈ A, ∀ w ∈ A, Cong 3 v w ∧ Cong (↑(p ^ 2 : ℕ) : ℤ) v w) :
    A.card ≤ Nat.sqrt ((3 ^ k - 1) ^ b * energy n) := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hh (v : V) (hv : v ∈ A) : dot v v = n := (mem_filter.mp (hs hv)).2
  have hf (v : V) (hv : v ∈ A) := can_walk (b * k) 0 v (by rw [hh v hv]; omega)
  choose! f Hf using hf
  have hbound : (A.image f).card ≤ (3 ^ k - 1) ^ b := by
    apply entropy hp hn ha b 0 x
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact ⟨mem_lang.mpr ⟨(Hf y hy).1, (Hf y hy).2.1⟩, y, (hc x hx y hy).2,
      ho y hy, hh y hy, (Hf y hy).2.2⟩
  rw [Nat.le_sqrt, ← sq]
  refine le_trans ?_ (Nat.mul_le_mul_right (energy n) hbound)
  unfold energy
  apply cauchy
  intro v hv w hw he
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hs hv, hs hw⟩, ?_⟩
  have ht := shadow h3 (hh _ hv) (hh _ hw) (Hf v hv).2.1 (Hf v hv).2.2
    (he.symm ▸ (Hf w hw).2.2 : legal (f v) w) (hc v hv w hw).1
  rw [(Hf v hv).1] at ht
  exact (show (9 : ℤ) ^ Nat.log 81 n ∣ 3 ^ (b * k) by
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul]; exact pow_dvd_pow _ hb).trans ht

private def entries (x : V) : Finset ℤ := {x.1.1, x.1.2, x.2, -x.1.1, -x.1.2, -x.2}

open scoped Classical in
private noncomputable def oriented (n : ℕ) := (S n).filter Oriented

private lemma mem_S {n : ℕ} {v : V} (h : dot v v = n) : v ∈ S n := by
  have hsq : (v.1.1) ^ 2 + (v.1.2) ^ 2 + v.2 ^ 2 = (n : ℤ) := (dot_self _).symm.trans h
  have hh (a : ℤ) (ha : a ^ 2 ≤ (n : ℤ)) : a ∈ Icc (-(n : ℤ)) n := by
    rw [mem_Icc]; constructor <;> nlinarith [Int.natCast_nonneg n]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hh _ (by nlinarith [sq_nonneg v.1.2, sq_nonneg v.2]),
      hh _ (by nlinarith [sq_nonneg v.1.1, sq_nonneg v.2])⟩,
    hh _ (by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2])⟩, h⟩

private lemma orient_triple {n : ℕ} (a b c : ℤ) (he : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ))
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 4 = 0) :
    ∃ u ∈ oriented n, a ∈ entries u ∧ b ∈ entries u ∧ c ∈ entries u := by
  classical
  by_cases h : 4 ∣ a + b
  · have hv : ((a, b), c) ∈ S n := mem_S (by rw [dot_self]; exact he)
    exact ⟨((a, b), c), mem_filter.mpr ⟨hv, h, by change 4 ∣ c; omega⟩, by simp [entries]⟩
  · have hv : ((a, -b), c) ∈ S n := mem_S (by rw [dot_self]; simpa using he)
    exact ⟨((a, -b), c), mem_filter.mpr ⟨hv, by change 4 ∣ a + -b; omega, by change 4 ∣ c; omega⟩,
      by simp [entries]⟩

-- Signed permutations reduce the sphere to points with a+b and c divisible by 4.
private lemma oriented_size {n : ℕ} (hn : n % 8 = 2) : (S n).card ≤ (oriented n).card * 216 := by
  let B (v : V) := (entries v ×ˢ entries v) ×ˢ entries v
  have hsub : S n ⊆ (oriented n).biUnion B := by
    rintro ⟨⟨x, y⟩, z⟩ hv
    have he : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by simpa [dot_self] using (mem_filter.mp hv).2
    have H : (x % 4 = 0 ∧ y % 2 = 1 ∧ z % 2 = 1) ∨
        (y % 4 = 0 ∧ x % 2 = 1 ∧ z % 2 = 1) ∨
        (z % 4 = 0 ∧ x % 2 = 1 ∧ y % 2 = 1) := by
      have := square8 x; have := square8 y; have := square8 z; omega
    rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨u, hu, hy, hz, hx⟩ := orient_triple (n := n) y z x (by linarith) h2 h3 h1
      exact mem_biUnion.mpr ⟨u, hu, mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hz⟩⟩
    · obtain ⟨u, hu, hx, hz, hy⟩ := orient_triple (n := n) x z y (by linarith) h2 h3 h1
      exact mem_biUnion.mpr ⟨u, hu, mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hz⟩⟩
    · obtain ⟨u, hu, hx, hy, hz⟩ := orient_triple x y z he h2 h3 h1
      exact mem_biUnion.mpr ⟨u, hu, mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hz⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v _
  have he : (entries v).card ≤ 6 := by
    unfold entries
    have h (x : ℤ) (s : Finset ℤ) (k : ℕ) (h : s.card ≤ k) : (insert x s).card ≤ k + 1 :=
      (card_insert_le x s).trans (Nat.succ_le_succ h)
    exact h _ _ 5 (h _ _ 4 (h _ _ 3 (h _ _ 2 (h _ _ 1 (card_singleton _).le))))
  unfold B; rw [card_product, card_product]
  exact Nat.mul_le_mul (Nat.mul_le_mul he he) he

private def colorBound : ℕ := 216 * (27 * 361 ^ 3)

private lemma colorBound_pos : 0 < colorBound := by decide

private lemma block_bound {n p k : ℕ} (h8 : n % 8 = 2) (h3 : n % 3 = 2) (hp : Allowed p)
    (hn : ¬ Hit p n) (ha : Avoid p k) {b : ℕ} (hb : 2 * Nat.log 81 n ≤ b * k) :
    (S n).card ^ 2 ≤ colorBound ^ 2 * (3 ^ k - 1) ^ b * energy n := by
  classical
  let m := p ^ 2
  have : NeZero m := ⟨(coprime_allowed hp).1.ne'⟩
  let T := (univ : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × (ZMod m × ZMod m × ZMod m)))
  have ht : T.card ≤ 27 * 361 ^ 3 := by
    have hm : m ≤ 361 := by unfold m; rcases hp with rfl | rfl | rfl | rfl <;> decide
    simp only [T, card_univ, Fintype.card_prod, ZMod.card]
    rw [show 27 = 3 * (3 * 3) by decide, show 361 ^ 3 = 361 * (361 * 361) by decide]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (Nat.mul_le_mul hm hm))
  have h : (oriented n).card ≤ T.card * Nat.sqrt ((3 ^ k - 1) ^ b * energy n) := by
    apply counting _ _ (fun c v => (residue 3 v, residue m v) = c)
    · exact fun v _ => ⟨_, mem_univ _, rfl⟩
    · intro c _ A hs hc
      apply one_residue h3 hp hn ha hb A (fun _ h => (mem_filter.mp (hs h)).1)
        (fun _ h => (mem_filter.mp (hs h)).2)
      intro v hv w hw
      have he := (hc v hv).trans (hc w hw).symm
      rw [Prod.mk.injEq, residue_iff, residue_iff] at he
      exact he
  have hx : (S n).card ≤ colorBound * Nat.sqrt ((3 ^ k - 1) ^ b * energy n) := by
    unfold colorBound
    rw [mul_assoc, mul_comm 216]
    exact (oriented_size h8).trans (Nat.mul_le_mul_right _
      (h.trans (Nat.mul_le_mul_right _ ht)))
  rw [mul_assoc (colorBound ^ 2)]
  exact (Nat.pow_le_pow_left hx 2).trans
    (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _))

open scoped Topology

private lemma lt_div_mul_add {k : ℕ} (hk : 0 < k) (n : ℕ) : n < n / k * k + k := by
  rw [mul_comm]
  have := Nat.mod_add_div n k
  have := Nat.mod_lt n hk
  omega

private lemma choose_delta (k : ℕ) :
    ∃ δ > (0 : ℝ), ((81 : ℝ) ^ k) ^ δ * (↑(3 ^ k - 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ k := by
  let f (t : ℝ) := ((81 : ℝ) ^ k) ^ t * (↑(3 ^ k - 1 : ℕ) : ℝ)
  have hf : Continuous f :=
    (Real.continuous_const_rpow (by positivity : (81 : ℝ) ^ k ≠ 0)).mul continuous_const
  have h0 : f 0 < 3 ^ k := by
    unfold f; rw [Real.rpow_zero, one_mul, Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast; linarith
  have H : ∀ᶠ t : ℝ in 𝓝[>] 0, f t < 3 ^ k :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hδ'⟩ := (H.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ', hδ.le⟩

-- Round the required length 2 log₈₁ n up to a whole number of blocks. The extra
-- block costs a fixed factor, leaving a power saving over √n.
private lemma level_power {k n b : ℕ} (hk : 0 < k) (hn : 0 < n) (hb : b = 2 * Nat.log 81 n / k + 1)
    {δ : ℝ} (hδ : 0 < δ) (hd : ((81 : ℝ) ^ k) ^ δ * (↑(3 ^ k - 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ k) :
    (↑((3 ^ k - 1) ^ b : ℕ) : ℝ) ≤ 3 ^ k * Real.sqrt n * (n : ℝ) ^ (-δ) := by
  let L := Nat.log 81 n
  have lo : 2 * L < b * k := by
    rw [hb, Nat.succ_mul _ k]; exact lt_div_mul_add hk _
  have hi : b * k ≤ 2 * L + k := by
    rw [hb, Nat.succ_mul _ k]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h1 : (n : ℝ) ≤ ((81 : ℝ) ^ k) ^ b := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 81) n
    have hle : n ≤ (81 ^ k) ^ b := by
      rw [← pow_mul, mul_comm k b]
      exact ht.le.trans (Nat.pow_le_pow_right (by decide) (by change L + 1 ≤ b * k; omega))
    exact_mod_cast hle
  have h2 : (3 : ℝ) ^ (2 * L) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_right_comm 2 L 2, pow_mul]
    exact_mod_cast (show (3 ^ (2 * 2)) ^ L ≤ n from Nat.pow_log_le_self 81 hn.ne')
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm _ ((n : ℝ) ^ δ)]
  calc
    _ ≤ (((81 : ℝ) ^ k) ^ b) ^ δ * (↑((3 ^ k - 1) ^ b : ℕ) : ℝ) := by gcongr
    _ = (((81 : ℝ) ^ k) ^ δ * (↑(3 ^ k - 1 : ℕ) : ℝ)) ^ b := by
      rw [mul_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
        mul_comm (b : ℝ), Real.rpow_mul_natCast (by positivity)]
    _ ≤ ((3 : ℝ) ^ k) ^ b := pow_le_pow_left₀ (by positivity) hd b
    _ ≤ 3 ^ k * Real.sqrt n := by
      rw [← pow_mul, mul_comm k b]
      apply le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi)
      rw [pow_add, mul_comm]; gcongr

private theorem path_bound :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, n % 8 = 2 → n % 3 = 2 → ∀ p, Allowed p →
      ¬ Hit p n → ((S n).card : ℝ) ^ 2 ≤ C * Real.sqrt n * (n : ℝ) ^ (-δ) * energy n := by
  obtain ⟨k, hk, ha⟩ := uniform_avoid
  obtain ⟨δ, hδ, hd⟩ := choose_delta k
  have hc := colorBound_pos
  refine ⟨δ, hδ, (colorBound : ℝ) ^ 2 * 3 ^ k, by positivity, ?_⟩
  intro n h8 h3 p hp hn
  let b := 2 * Nat.log 81 n / k + 1
  have hb : 2 * Nat.log 81 n ≤ b * k := by
    unfold b; rw [Nat.succ_mul _ k]
    exact (lt_div_mul_add hk _).le
  have hh := (Nat.cast_le (α := ℝ)).mpr (block_bound h8 h3 hp hn (ha p hp) hb)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc ((colorBound : ℝ) ^ 2 * 3 ^ k), mul_assoc]
  have ht := level_power hk (show 0 < n by omega) (rfl : b = _) hδ hd
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact ht) (by positivity)

-- A missed congruence gives two incompatible bounds: the sphere has size at least
-- a constant times n^(1/2−ε), but its square is bounded by n^(1/2−4ε) times the energy.
private theorem hitting : Hitting := by
  obtain ⟨δ, hδ, C, hC, hp⟩ := path_bound
  let ε := δ / 4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B, hB, hb⟩ := close_pairs ε hε
  obtain ⟨c, hc, hl⟩ := Sphere.sphere_lower ε hε
  have he : ∀ᶠ n : ℕ in atTop, (2 * C + B * C / c) / c < (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn1 h8 h3 p hq
  by_contra hh
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := by linarith
  have hL := hl n h8
  rw [← card_S] at hL
  have hU := (hp n h8 h3 p hq hh).trans (mul_le_mul_of_nonneg_left (hb n h3) (by positivity))
  set r := ((S n).card : ℝ)
  set x := (n : ℝ) ^ ε
  set y := Real.sqrt n
  have hx : 1 ≤ x := Real.one_le_rpow hn' hε.le
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by unfold y; positivity
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ hx0] at hL
  have hr0 : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hL) hx0.le
  have hpow : (n : ℝ) ^ (-δ) = (x ^ 4)⁻¹ := by
    unfold x; rw [Real.rpow_neg hn0.le, ← Real.rpow_mul_natCast hn0.le]
    congr 2; unfold ε; push_cast; ring
  rw [hpow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hU
  have e1 : C * y * (2 * r + B * y * x) ≤ (2 * C + B * C / c) * y * r * x ^ 2 := by
    have hh1 : 2 * C * y * r ≤ 2 * C * y * r * x ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)
    have hh2 : B * C * y * y * x ≤ B * C / c * y * r * x ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ B * C * y * x by positivity)]
    linarith
  have e2 : (2 * C + B * C / c) * y < r * x ^ 2 := by
    rw [div_lt_iff₀ hc] at hn
    linarith [mul_lt_mul_of_pos_right hn hy0, mul_le_mul_of_nonneg_right hL hx0.le]
  have e3 := mul_lt_mul_of_pos_right e2 (by positivity : 0 < r * x ^ 2)
  linarith

end Walk

/--
**Large integers are sums of three powerful numbers.**
Every sufficiently large integer is the sum of at most three powerful numbers, a positive integer
$m$ being powerful when $p^2 \mid m$ for every prime $p \mid m$.

It asserts the proposition [Erdős Problem 941 (sums of at most three powerful
numbers)](sum-of-at-most-three-powerful.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #941, https://www.erdosproblems.com/941 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This was given in 1986 in the
  Oberwolfach problem book as a problem of Erdős and Ivić. It was proved by Heath-Brown [He88].").
- D. R. Heath-Brown, Ternary quadratic forms and sums of three square-full numbers (1988), 137–163.
-/
public theorem sumOfAtMostThreePowerful_holds : sumOfAtMostThreePowerful := by
  filter_upwards [Walk.reduction Walk.hitting] with n hn
  by_cases hE : ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)
  · obtain ⟨a, b, rfl⟩ := hE
    cases a with
    | zero => exact hn (by simp)
    | succ a =>
      rw [pow_succ, mul_assoc]
      exact rep_four_pow_mul (rep_four_mul_eight_mul_add_seven b) a
  · exact rep_of_not_exceptional hE

end MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted
