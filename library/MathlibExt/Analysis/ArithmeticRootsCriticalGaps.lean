/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Critical points of polynomials with equally spaced roots

This file proves the outward gap inequality for the critical points of a polynomial whose
simple roots form a finite real arithmetic progression (Erdős Problem 1114).

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-30007164` (`EP-1114`)), CC BY 4.0. Original source: T. F. Bloom, *Erdős Problems*,
Problem #1114 (not read; unverified).
-/

open Finset Real Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ArithmeticRootsCriticalGapsErdosProblem1114Wanted

noncomputable section

-- The first four reciprocal moments of a finite progression control the phase curvature.
private def moment (n k : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range n, ((r + i)⁻¹) ^ k

private lemma moment_succ (n k : ℕ) (r : ℝ) :
    moment (n + 1) k r = (r⁻¹) ^ k + moment n k (r + 1) := by
  simp only [moment, sum_range_succ', Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  simp_rw [show ∀ i : ℕ, r + (i + 1 : ℝ) = r + 1 + i by intro; ring]
  exact add_comm _ _

private lemma moment_pos (n k : ℕ) {r : ℝ} (hr : 1 ≤ r) : 0 < moment (n + 1) k r := by
  have h : 0 < r := by linarith
  rw [moment_succ, moment]
  positivity

private lemma moment_two_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    moment n 2 r ≤ 1 / (r - 1 / 2) := by
  induction n generalizing r with
  | zero => simp only [moment, range_zero, sum_empty]; exact one_div_nonneg.mpr (by linarith)
  | succ n ih =>
    rw [moment_succ]
    apply (add_le_add_right (ih (r := r + 1) (by linarith)) _).trans
    have ha : 0 < r - 1 / 2 := by linarith
    have hb : 0 < r + 1 - 1 / 2 := by linarith
    have hc : 0 < r := by linarith
    field_simp (disch := linarith)
    have hd : 0 < (r + 1) * 2 - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith

private lemma moment_two_sq_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    2 * moment n 2 r ^ 2 ≤ 5 * moment n 3 r := by
  induction n generalizing r with
  | zero => simp [moment]
  | succ n ih =>
    have hr' : 1 ≤ r + 1 := by linarith
    have h : 0 < r := by linarith
    have bound : 2 * r⁻¹ ^ 2 + 4 * moment n 2 (r + 1) ≤ 5 * r⁻¹ := by
      apply le_trans (b := 2 * r⁻¹ ^ 2 + 4 * (1 / (r + 1 - 1 / 2)))
      · gcongr; exact moment_two_le n hr'
      have hp : 0 < r + 1 - 1 / 2 := by linarith
      field_simp (disch := linarith)
      have hd : 0 < 2 * (r + 1) - 1 := by linarith
      rw [div_le_div_iff₀ (by positivity) h]
      nlinarith [mul_nonneg h.le (sq_nonneg (r - 1)), mul_nonneg h.le (sub_nonneg.mpr hr)]
    rw [moment_succ, moment_succ n 3]
    linarith only [ih hr', mul_le_mul_of_nonneg_right bound (sq_nonneg r⁻¹)]

private lemma moment_mul_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    2 * moment (n + 1) 2 r * moment (n + 1) 3 r ≤ 5 * moment (n + 1) 4 r := by
  have cs : moment (n + 1) 3 r ^ 2 ≤ moment (n + 1) 2 r * moment (n + 1) 4 r := by
    have h := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun i ↦ (r + i)⁻¹)
      (fun i ↦ (r + i)⁻¹ ^ 2)
    unfold moment
    ring_nf at h ⊢
    exact h
  apply le_of_mul_le_mul_left _ (moment_pos n 2 hr)
  linarith only [cs, mul_le_mul_of_nonneg_right (moment_two_sq_le (n + 1) hr)
    (moment_pos n 3 hr).le]

private lemma hasDerivAt_moment (n k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    HasDerivAt (moment n (k + 1)) (-((k : ℝ) + 1) * moment n (k + 2) r) r := by
  unfold moment
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hr0 : 0 < r := by linarith
  have hi : r + i ≠ 0 := by positivity
  convert! (((hasDerivAt_id' r).add_const (i : ℝ)).inv hi).pow (k + 1) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_add, Pi.inv_apply,
    div_eq_mul_inv, ← inv_pow]
  ring

private lemma increasing_of_deriv {f : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (h : ∀ t ∈ Icc r s, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f r ≤ f s := by
  obtain he | he := hrs.eq_or_lt
  · rw [he]
  choose d hd hd0 using fun t : Icc r s ↦ h t t.property
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f he
    (fun x hx ↦ (hd ⟨x, hx⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd ⟨x, Ioo_subset_Icc_self hx⟩).differentiableAt.differentiableWithinAt)
  rw [(hd ⟨t, Ioo_subset_Icc_self ht⟩).deriv] at ht'
  have hn := hd0 ⟨t, Ioo_subset_Icc_self ht⟩
  rw [ht', le_div_iff₀ (sub_pos.mpr he), zero_mul] at hn
  exact sub_nonneg.mp hn

private lemma moment_comparison (n : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    4 * (s - r) * moment (n + 1) 2 r * moment (n + 1) 2 s ≤
        5 * (moment (n + 1) 2 r - moment (n + 1) 2 s) ∧
    3 * (moment (n + 1) 2 r ^ 2 - moment (n + 1) 2 s ^ 2) ≤
        10 * (moment (n + 1) 3 r - moment (n + 1) 3 s) := by
  constructor
  · have h : 5 / moment (n + 1) 2 r - 4 * r ≤ 5 / moment (n + 1) 2 s - 4 * s := by
      apply increasing_of_deriv (f := fun t ↦ 5 / moment (n + 1) 2 t - 4 * t) hrs
      intro t ht
      have ht1 := hr.trans ht.1
      have hp := moment_pos n 2 ht1
      refine ⟨_, (((hasDerivAt_moment (n + 1) 1 ht1).inv hp.ne').const_mul 5).sub
        ((hasDerivAt_id' t).const_mul 4) |>.congr_of_eventuallyEq ?_, ?_⟩
      · exact Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]
      · norm_num
        field_simp
        linarith [moment_two_sq_le (n + 1) ht1]
    have hp := moment_pos n 2 hr
    have hq := moment_pos n 2 (hr.trans hrs)
    field_simp at h
    linarith only [h]
  · have h : 3 * moment (n + 1) 2 r ^ 2 - 10 * moment (n + 1) 3 r ≤
        3 * moment (n + 1) 2 s ^ 2 - 10 * moment (n + 1) 3 s := by
      apply increasing_of_deriv
        (f := fun t ↦ 3 * moment (n + 1) 2 t ^ 2 - 10 * moment (n + 1) 3 t) hrs
      intro t ht
      have ht1 := hr.trans ht.1
      refine ⟨_, (((hasDerivAt_moment (n + 1) 1 ht1).pow 2).const_mul 3).sub
        ((hasDerivAt_moment (n + 1) 2 ht1).const_mul 10), ?_⟩
      norm_num
      linarith [moment_mul_le n ht1]
    linarith only [h]

-- Cauchy--Schwarz controls the difference of the first moments by the second moments.
private lemma moment_diff_sq (n : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (moment n 1 r - moment n 1 s) ^ 2 ≤ (s - r) ^ 2 * (moment n 2 r * moment n 2 s) := by
  have eq : moment n 1 r - moment n 1 s =
      (s - r) * ∑ i ∈ range n, (r + i)⁻¹ * (s + i)⁻¹ := by
    rw [moment, moment, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hr0 : 0 < r := by linarith
    have hs0 : 0 < s := by linarith
    field_simp
    ring
  rw [eq, mul_pow]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

-- Write A, B for the two second moments, T and V for the differences of the first
-- and third. This is the sign of the derivative of (A+B)/(π²+T²) after clearing factors.
private lemma curvature_bound {A B T V h : ℝ} (ha : 0 < A) (hb : 0 < B) (hh : 0 ≤ h)
    (hT : T ^ 2 ≤ h ^ 2 * (A * B)) (hD : 4 * h * A * B ≤ 5 * (A - B))
    (hV : 3 * (A ^ 2 - B ^ 2) ≤ 10 * V) : T * (A + B) ^ 2 ≤ (π ^ 2 + T ^ 2) * V := by
  have hAB : 0 ≤ A - B := by linarith only [hD, show 0 ≤ 4 * h * A * B by positivity]
  have h₁ : (10 * T * (A + B)) ^ 2 ≤ (25 ^ 2 + 100 * T ^ 2) * (A - B) ^ 2 := by
    have hd := pow_le_pow_left₀ (by positivity) hD 2
    linarith only [hd, mul_le_mul_of_nonneg_right hT (show 0 ≤ A * B by positivity)]
  have h₂ : 25 ^ 2 + 100 * T ^ 2 ≤ (3 * (π ^ 2 + T ^ 2)) ^ 2 := by
    apply le_trans (b := (3 * (9 + T ^ 2)) ^ 2)
    · linarith only [sq_nonneg T, sq_nonneg (T ^ 2)]
    · have : 9 ≤ π ^ 2 := by nlinarith [pi_gt_three]
      gcongr
  have h₃ : 10 * T * (A + B) ≤ 3 * (π ^ 2 + T ^ 2) * (A - B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (3 * _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ A + B by positivity),
    mul_le_mul_of_nonneg_left hV (show 0 ≤ π ^ 2 + T ^ 2 by positivity)]

private def tailDiff (n : ℕ) (m x : ℝ) : ℝ :=
  moment (n + 1) 1 (m - x + 1) - moment (n + 1) 1 (x + 1)

private def tailSum (n : ℕ) (m x : ℝ) : ℝ :=
  moment (n + 1) 2 (m - x + 1) + moment (n + 1) 2 (x + 1)

private def phase (n : ℕ) (m x : ℝ) : ℝ := arctan (tailDiff n m x / π) / π

private def phaseSlope (n : ℕ) (m x : ℝ) : ℝ := tailSum n m x / (π ^ 2 + tailDiff n m x ^ 2)

private lemma hasDerivAt_tailDiff (n : ℕ) {m x : ℝ} (hx : x ∈ Icc 0 m) :
    HasDerivAt (tailDiff n m) (tailSum n m x) x := by
  have hr : 1 ≤ m - x + 1 := by linarith [hx.2]
  have hs : 1 ≤ x + 1 := by linarith [hx.1]
  convert! ((hasDerivAt_moment (n + 1) 0 hr).comp x
    (((hasDerivAt_id' x).const_sub m).add_const 1)).sub
    ((hasDerivAt_moment (n + 1) 0 hs).comp x ((hasDerivAt_id' x).add_const 1)) using 1
  simp [tailSum]

private lemma hasDerivAt_phase (n : ℕ) {m x : ℝ} (hx : x ∈ Icc 0 m) :
    HasDerivAt (phase n m) (phaseSlope n m x) x := by
  convert! (((hasDerivAt_tailDiff n hx).div_const π).arctan.div_const π) using 1
  unfold phaseSlope
  field_simp

private lemma phaseSlope_mono (n : ℕ) {m u v : ℝ} (hu : m / 2 ≤ u) (hv : v ≤ m)
    (huv : u ≤ v) : phaseSlope n m u ≤ phaseSlope n m v := by
  apply increasing_of_deriv huv
  intro x hx
  have hx' : x ∈ Icc 0 m := by constructor <;> linarith [hx.1, hx.2]
  have hr : 1 ≤ m - x + 1 := by linarith [hx'.2]
  have hs : 1 ≤ x + 1 := by linarith [hx'.1]
  have hrs : m - x + 1 ≤ x + 1 := by linarith [hx.1]
  let V := moment (n + 1) 3 (m - x + 1) - moment (n + 1) 3 (x + 1)
  have hS : HasDerivAt (tailSum n m) (2 * V) x := by
    convert! ((hasDerivAt_moment (n + 1) 1 hr).comp x
      (((hasDerivAt_id' x).const_sub m).add_const 1)).add
      ((hasDerivAt_moment (n + 1) 1 hs).comp x ((hasDerivAt_id' x).add_const 1)) using 1
    simp [V]
    ring
  have hT := hasDerivAt_tailDiff n hx'
  have hp : π ^ 2 + tailDiff n m x ^ 2 ≠ 0 := by positivity
  refine ⟨_, hS.div ((hT.pow 2).const_add (π ^ 2)) hp, div_nonneg ?_ (sq_nonneg _)⟩
  obtain ⟨hD, hV⟩ := moment_comparison n hr hrs
  have hb : tailDiff n m x * tailSum n m x ^ 2 ≤ (π ^ 2 + tailDiff n m x ^ 2) * V :=
    curvature_bound (moment_pos n 2 hr) (moment_pos n 2 hs) (sub_nonneg.mpr hrs)
      (moment_diff_sq _ hr hs) hD hV
  norm_num
  linarith only [hb]

private lemma phase_secant (n : ℕ) {m x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z ≤ m) (hc : m ≤ x + y) :
    (phase n m y - phase n m x) * (z - y) ≤ (phase n m z - phase n m y) * (y - x) := by
  have mvt : ∀ a b : ℝ, 0 ≤ a → b ≤ m → a < b →
      ∃ u ∈ Ioo a b, phaseSlope n m u = (phase n m b - phase n m a) / (b - a) := by
    intro a b ha hb hab
    have h : ∀ t ∈ Icc a b, HasDerivAt (phase n m) (phaseSlope n m t) t :=
      fun _ ht ↦ hasDerivAt_phase n ⟨ha.trans ht.1, ht.2.trans hb⟩
    exact exists_hasDerivAt_eq_slope _ _ hab
      (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ h t (Ioo_subset_Icc_self ht))
  obtain ⟨u, hu, hu'⟩ := mvt x y hx (by linarith) hxy
  obtain ⟨v, hv, hv'⟩ := mvt y z (by linarith) hz hyz
  rw [← div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz), ← hu', ← hv']
  rcases le_total (m / 2) u with h | h
  · exact phaseSlope_mono n h (hv.2.le.trans hz) (hu.2.trans hv.1).le
  · have e : phaseSlope n m (m - u) = phaseSlope n m u := by
      simp only [phaseSlope, tailSum, tailDiff, sub_sub_cancel]
      rw [add_comm (moment _ _ _), sub_sq_comm]
    rw [← e]
    exact phaseSlope_mono n (by linarith) (hv.2.le.trans hz) (by linarith [hu.1, hv.1])

-- Pair the poles at ±(j+1), taking the real part of the cotangent expansion.
private lemma tendsto_cot_pairs {x : ℝ} (hx : (x : ℂ) ∈ Complex.integerComplement) :
    Tendsto (fun n : ℕ ↦ x⁻¹ + ∑ j ∈ range n,
      ((x - (j + 1 : ℝ))⁻¹ + (x + (j + 1 : ℝ))⁻¹)) atTop (𝓝 (π * cot (π * x))) := by
  have h := (tendsto_logDeriv_euler_cot_sub hx).const_add (1 / (x : ℂ))
  rw [add_sub_cancel] at h
  have h' : Tendsto (fun n : ℕ ↦ ((x⁻¹ + ∑ j ∈ range n,
      ((x - (j + 1 : ℝ))⁻¹ + (x + (j + 1 : ℝ))⁻¹) : ℝ) : ℂ)) atTop
      (𝓝 ((π * cot (π * x) : ℝ) : ℂ)) := by
    simpa [cotTerm, one_div] using h
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h'

-- Removing the vanishing logarithmic derivative leaves both outside tails. The extra
-- `m` terms on the negative side, due to the asymmetric truncation, tend to zero.
private lemma tendsto_tailDiff {m : ℕ} {x : ℝ} (hx : (x : ℂ) ∈ Complex.integerComplement)
    (hzero : ∑ j ∈ range (m + 1), (x - j)⁻¹ = 0) :
    Tendsto (fun n ↦ tailDiff n m x) atTop (𝓝 (-(π * cot (π * x)))) := by
  let extra := fun n : ℕ ↦ ∑ j ∈ range m, (x + (↑(n + 1 + j) + 1 : ℝ))⁻¹
  have he : Tendsto extra atTop (𝓝 0) := by
    have hi : ∀ j ∈ range m, Tendsto (fun n : ℕ ↦ (x + (↑(n + 1 + j) + 1 : ℝ))⁻¹)
        atTop (𝓝 (0 : ℝ)) := by
      intro j _
      apply Tendsto.inv_tendsto_atTop
      simp only [Nat.cast_add, Nat.cast_one]
      exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
          tendsto_natCast_atTop_atTop)))
    simpa [extra] using tendsto_finsetSum (range m) hi
  have hn : Tendsto (fun n : ℕ ↦ m + (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  have h := he.sub ((tendsto_cot_pairs hx).comp hn)
  rw [zero_sub] at h
  apply h.congr'
  refine Eventually.of_forall fun n ↦ ?_
  simp only [Function.comp_apply, sum_add_distrib]
  rw [sum_range_add, Nat.add_comm m (n + 1), sum_range_add _ (n + 1) m]
  rw [sum_range_succ'] at hzero
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero] at hzero
  have hR : ∑ j ∈ range (n + 1), (x - (↑(m + j) + 1 : ℝ))⁻¹ =
      -moment (n + 1) 1 (m - x + 1) := by
    rw [moment, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_one, ← inv_neg, Nat.cast_add]
    congr 1
    ring
  have hL : ∑ j ∈ range (n + 1), (x + (j + 1 : ℝ))⁻¹ = moment (n + 1) 1 (x + 1) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_one, show x + (j + 1 : ℝ) = x + 1 + j by ring]
  rw [hR, hL]
  unfold extra tailDiff
  linarith only [hzero]

private lemma not_integer {x : ℝ} {i : ℕ} (hx : x ∈ Ioo (i : ℝ) (i + 1)) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨z, hz⟩
  have he : (z : ℝ) = x := by exact_mod_cast hz
  rw [← he] at hx
  have ha : (i : ℤ) < z := by exact_mod_cast hx.1
  have hb : z < (i : ℤ) + 1 := by exact_mod_cast hx.2
  omega

private lemma tendsto_phase {m i : ℕ} {x : ℝ} (hx : x ∈ Ioo (i : ℝ) (i + 1))
    (hzero : ∑ j ∈ range (m + 1), (x - j)⁻¹ = 0) :
    Tendsto (fun n ↦ phase n m x) atTop (𝓝 (x - i - 1 / 2)) := by
  have h := (tendsto_tailDiff (not_integer hx) hzero).div_const π
  have he : -(π * cot (π * x)) / π = tan (π * (x - i - 1 / 2)) := by
    rw [show π * (x - i - 1 / 2) = -(π/2 - π*x) - i * π by ring,
      tan_sub_nat_mul_pi, tan_neg, tan_pi_div_two_sub, ← cot_inv_eq_tan, inv_inv]
    field_simp
  rw [he] at h
  have ht := ((continuous_arctan.tendsto _).comp h).div_const π
  have ha : -(π/2) < π * (x - i - 1 / 2) := by nlinarith [hx.1, pi_pos]
  have hb : π * (x - i - 1 / 2) < π/2 := by nlinarith [hx.2, pi_pos]
  rw [arctan_tan ha hb, mul_div_cancel_left₀ _ pi_ne_zero] at ht
  exact ht

private lemma gaps_of_phase {m x y z i : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z ≤ m)
    (htx : Tendsto (fun n ↦ phase n m x) atTop (𝓝 (x - i - 1 / 2)))
    (hty : Tendsto (fun n ↦ phase n m y) atTop (𝓝 (y - (i + 1) - 1 / 2)))
    (htz : Tendsto (fun n ↦ phase n m z) atTop (𝓝 (z - (i + 2) - 1 / 2))) :
    (m ≤ x + y → y - x ≤ z - y) ∧ (y + z ≤ m → z - y ≤ y - x) := by
  have h₁ := (hty.sub htx).mul_const (z - y)
  have h₂ := (htz.sub hty).mul_const (y - x)
  constructor
  · intro h
    have := le_of_tendsto_of_tendsto' h₁ h₂ (fun n ↦ phase_secant n hx hxy hyz hz h)
    linarith only [this]
  · intro h
    have he (n : ℕ) (t : ℝ) : phase n m (m - t) = -phase n m t := by
      simp only [phase, tailDiff, sub_sub_cancel, ← neg_sub (moment _ _ (m - t + 1))
        (moment _ _ (t + 1)), neg_div, arctan_neg]
    have := le_of_tendsto_of_tendsto' h₂ h₁ fun n ↦ by
      have hh := phase_secant (m := m) (x := m - z) (y := m - y) (z := m - x) n
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [he, he, he] at hh
      linarith only [hh]
    linarith only [this]

end

public section

/-- The monic polynomial whose roots are the arithmetic progression `a, a + d, …, a + m d`.

Source: [T. F. Bloom, *Erdős Problems* (Problem #1114)][bloomErdos1114] (not read; unverified). -/
@[expose] noncomputable def apPolynomial (a d : ℝ) (m : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (a + i * d))

/-- Erdős Problem 1114: for real `a`, `d > 0` and `m ∈ ℕ`, let `f` be the real polynomial
`∏_{i=0}^{m} (x - (a + i d))`, whose roots `a₀ = a < a₁ < ⋯ < a_m = a + m d` are simple; then
the gaps between consecutive zeros of `f'` do not decrease from the midpoint `(a₀ + a_m) / 2`
outward: for
consecutive zeros `x < y < z` of `f'`, the gap `[x, y]` is at most `[y, z]` when the midpoint of
`[x, y]` is at or right of the centre, and at least `[y, z]` when the midpoint of `[y, z]` is at or
left of it.

Source: [T. F. Bloom, *Erdős Problems* (Problem #1114)][bloomErdos1114] (not read; unverified). -/
@[expose] def criticalGapsIncreaseOutward : Prop :=
  ∀ (a d : ℝ) (m : ℕ), 0 < d → ∀ x y z : ℝ, x < y → y < z →
    (apPolynomial a d m).derivative.IsRoot x → (apPolynomial a d m).derivative.IsRoot y →
    (apPolynomial a d m).derivative.IsRoot z →
    (∀ w, (apPolynomial a d m).derivative.IsRoot w → w ≤ x ∨ w = y ∨ z ≤ w) →
    (a + m * d / 2 ≤ (x + y) / 2 → y - x ≤ z - y) ∧
      ((y + z) / 2 ≤ a + m * d / 2 → z - y ≤ y - x)

end

open Polynomial

private lemma phase_at_root {a d x : ℝ} {m i : ℕ} (hd : 0 < d)
    (hx : x ∈ Ioo (i : ℝ) (i + 1)) (h : (apPolynomial a d m).derivative.IsRoot (a + x * d)) :
    Tendsto (fun n ↦ phase n m x) atTop (𝓝 (x - i - 1 / 2)) := by
  apply tendsto_phase hx
  let f := fun (j : ℕ) (t : ℝ) ↦ a + t * d - (a + j * d)
  have hne (j : ℕ) : f j x ≠ 0 := by
    have hj : x ≠ (j : ℝ) := by
      intro e
      apply Complex.mem_integerComplement_iff.mp (not_integer hx)
      exact ⟨j, by rw [e]; simp⟩
    dsimp [f]
    rw [show a + x * d - (a + j * d) = (x - j) * d by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hj) hd.ne'
  have hf (j : ℕ) : HasDerivAt (f j) d x := by
    simpa [f] using (((hasDerivAt_id' x).mul_const d).const_add a).sub_const (a + j * d)
  have hprod : (fun t ↦ ∏ j ∈ range (m + 1), f j t) =
      fun t ↦ (apPolynomial a d m).eval (a + t * d) := by
    ext t
    simp [apPolynomial, eval_prod, f]
  have hlog := logDeriv_fun_prod (s := range (m + 1)) (f := f) (x := x)
    (fun j _ ↦ hne j) (fun j _ ↦ (hf j).differentiableAt)
  have hp := ((apPolynomial a d m).hasDerivAt (a + x * d)).comp x
    (((hasDerivAt_id' x).mul_const d).const_add a)
  rw [IsRoot.def] at h
  rw [hprod, logDeriv_apply, show deriv (fun t ↦ (apPolynomial a d m).eval (a + t * d)) x = 0
    from hp.deriv.trans (by rw [h, zero_mul]), zero_div] at hlog
  rw [hlog]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [logDeriv_apply, (hf j).deriv]
  dsimp [f]
  rw [show a + x * d - (a + j * d) = (x - j) * d by ring, div_mul_eq_div_div_swap,
    div_self hd.ne', one_div]

private lemma index_roots (a : ℝ) {d : ℝ} (m : ℕ) (hd : 0 < d) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ Ioo (i.val : ℝ) (i.val + 1)) ∧ StrictMono t ∧
      ∀ x, (apPolynomial a d m).derivative.IsRoot x ↔ ∃ i, a + t i * d = x := by
  classical
  let p := apPolynomial a d m
  have hp (i : ℕ) (hi : i ≤ m) : p.eval (a + i * d) = 0 := by
    simp only [p, apPolynomial, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hi)) (sub_self _)
  have hi (i : Fin m) : ∃ t ∈ Ioo (i.val : ℝ) (i.val + 1),
      p.derivative.IsRoot (a + t * d) := by
    let g := fun x ↦ p.eval (a + x * d)
    have hg (t : ℝ) : HasDerivAt g (p.derivative.eval (a + t * d) * d) t := by
      simpa [g, Function.comp_def] using (p.hasDerivAt (a + t * d)).comp t
        (((hasDerivAt_id' t).mul_const d).const_add a)
    have he : g i.val = g (i.val + 1) := by
      simpa [g] using (hp _ i.isLt.le).trans (hp (i.val + 1) i.isLt).symm
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_zero (f := g)
      (f' := fun t ↦ p.derivative.eval (a + t * d) * d) (by linarith : (i.val : ℝ) < i.val + 1)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) he (fun t _ ↦ hg t)
    exact ⟨t, ht, (mul_eq_zero.mp h).resolve_right hd.ne'⟩
  choose t ht hroot using hi
  have hmono : StrictMono t := by
    intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (ht i).2.trans_le (hij'.trans (ht j).1.le)
  let w := fun i ↦ a + t i * d
  have hw : StrictMono w :=
    fun _ _ hij ↦ add_lt_add_right (mul_lt_mul_of_pos_right (hmono hij) hd) _
  have hdeg : p.natDegree = m + 1 := by
    simp only [p, apPolynomial, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have hne : p.derivative ≠ 0 := by simp [derivative_eq_zero, hdeg]
  have he : Finset.univ.image w = p.derivative.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hroot i))
    · rw [Finset.card_image_of_injective _ hw.injective, card_univ, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans (p.derivative.card_roots'.trans
        (by rw [natDegree_derivative, hdeg, Nat.add_sub_cancel]))
  refine ⟨t, ht, hmono, fun x ↦ ?_⟩
  change p.derivative.IsRoot x ↔ _
  rw [← mem_roots hne, ← Multiset.mem_toFinset, ← he]
  simp [w]

public section

/--
**Bálint's theorem on gaps between critical points.**
For real $a$, $d > 0$ and $m \in \mathbb{N}$, let $f(x) = \prod_{i=0}^{m} (x - (a + id))$, a real
polynomial whose roots $a < a + d < \dots < a + md$ are simple, real and in arithmetic progression.
The gaps between consecutive zeros of $f'$ do not decrease moving outwards from the midpoint
$a + md/2$ of the extreme roots: for consecutive zeros $x < y < z$ of $f'$, $y - x \le z - y$ when
the midpoint of $[x, y]$ is at or to the right of the centre, and $z - y \le y - x$ when the
midpoint of $[y, z]$ is at or to the left of it.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #1114, <https://www.erdosproblems.com/1114>
(read 9 December 2026): "Let $f(x)\in \mathbb{R}[x]$ be a polynomial of degree $n$ whose roots
$\{a_0<\cdots<a_n\}$ are all real and form an arithmetic progression. The differences between
consecutive zeros of $f'(x)$, beginning from the midpoint of $(a_0,a_m)$ towards the endpoints, are
monotonically increasing." "This was proved by Balint [Ba60b]." "Some generalisations of this were
given by Lorch [Lo76]."

Source: T. F. Bloom, *Erdős Problems*, Problem #1114, <https://www.erdosproblems.com/1114>; E.
Bálint, Proof of a conjecture of P. Erdős, Mat. Lapok (1960), 33–40, and L. Lorch, Some monotonicity
properties of polynomials with equally spaced zeros, Acta Math. Acad. Sci. Hungar. (1976), 293–300,
as cited there.
-/
public theorem criticalGapsIncreaseOutward_holds : criticalGapsIncreaseOutward := by
  intro a d m hd x y z hxy hyz hx hy hz hcon
  obtain ⟨t, ht, hmono, hroots⟩ := index_roots a m hd
  obtain ⟨i, rfl⟩ := (hroots x).mp hx
  obtain ⟨j, rfl⟩ := (hroots y).mp hy
  obtain ⟨k, rfl⟩ := (hroots z).mp hz
  have hw : StrictMono (fun l ↦ a + t l * d) :=
    fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_right (hmono h) hd) _
  have hij : i < j := hw.lt_iff_lt.mp hxy
  have hjk : j < k := hw.lt_iff_lt.mp hyz
  have hidx (l : Fin m) : l ≤ i ∨ l = j ∨ k ≤ l := by
    rcases hcon _ ((hroots _).mpr ⟨l, rfl⟩) with hl | hl | hl
    · exact Or.inl (hw.le_iff_le.mp hl)
    · exact Or.inr (Or.inl (hw.injective hl))
    · exact Or.inr (Or.inr (hw.le_iff_le.mp hl))
  have hj : j.val = i.val + 1 := by
    have := hidx ⟨i.val + 1, by omega⟩
    simp only [Fin.le_def, Fin.ext_iff] at this
    omega
  have hk : k.val = i.val + 2 := by
    have := hidx ⟨j.val + 1, by omega⟩
    simp only [Fin.le_def, Fin.ext_iff] at this
    omega
  have hty := phase_at_root hd (ht j) hy
  have htz := phase_at_root hd (ht k) hz
  rw [hj, Nat.cast_add, Nat.cast_one] at hty
  rw [hk, Nat.cast_add, Nat.cast_ofNat] at htz
  have hx0 : 0 ≤ t i := (Nat.cast_nonneg _).trans (ht i).1.le
  have hz0 : t k ≤ m := (ht k).2.le.trans (by exact_mod_cast k.isLt)
  obtain ⟨hr, hl⟩ := gaps_of_phase hx0 (hmono hij) (hmono hjk) hz0
    (phase_at_root hd (ht i) hx) hty htz
  constructor
  · intro hc
    have hm : (m : ℝ) ≤ t i + t j := le_of_mul_le_mul_right (by linarith only [hc]) hd
    linarith only [mul_le_mul_of_nonneg_right (hr hm) hd.le]
  · intro hc
    have hm : t j + t k ≤ (m : ℝ) := le_of_mul_le_mul_right (by linarith only [hc]) hd
    linarith only [mul_le_mul_of_nonneg_right (hl hm) hd.le]

end

end MathlibExt.Analysis.ArithmeticRootsCriticalGapsErdosProblem1114Wanted
