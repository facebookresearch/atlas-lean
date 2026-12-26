/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Knuth's old sum, generalizations and related sums

Proofs of the statements from Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations
and Related Sums*, INTEGERS 26 (2026), Article A19 (preprint arXiv:2412.00040).

## Route

Every identity is obtained by integrating a pointwise identity over `[0, π]` against a weight
built from `cos (x / 2)` and `sin (x / 2)`, and evaluating each term with the half-angle Beta
integral `integral_cos_half_cpow_mul_sin_half_cpow` (equation (10) of the source), written `hJ`
below. For a polynomial identity `∑ f(k) (1+t)^{p(k)} = ∑ g(k) t^{q(k)}` the pointwise identity
is the polynomial identity at a suitable `t = t(x)`, e.g. `t = -sin²(x/2)` or `t = cos x`.
-/

namespace MetaMathlibExt

open Finset MeasureTheory intervalIntegral

/-! ## Private machinery -/

/-- The half-angle integral `∫₀^π cos(x/2)^a sin(x/2)^b dx`, in closed form. -/
noncomputable def hJ (a b : ℂ) : ℂ :=
  (2 : ℂ) ^ (-a - b) * Real.pi * gammaBinom a (a / 2) * gammaBinom b (b / 2) *
    (gammaBinom ((a + b) / 2) (a / 2))⁻¹

lemma ko_mul_sq_cpow_half_sub_one {s : ℝ} (hs : 0 < s) (z : ℂ) :
    (s : ℂ) * ((s ^ 2 : ℝ) : ℂ) ^ ((z + 1) / 2 - 1) = (s : ℂ) ^ z := by
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs.le hs.le,
    ← Complex.cpow_add _ _ hn]
  conv_lhs => lhs; rw [← Complex.cpow_one (s : ℂ)]
  rw [← Complex.cpow_add _ _ hn]
  congr 1
  ring

lemma ko_sin_cos_half_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩⟩

lemma ko_beta_pullback {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (u v : ℂ) :
    (Real.sin (x / 2) * Real.cos (x / 2)) •
        ((((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) ^ ((v + 1) / 2 - 1)) *
          (1 - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ)) ^ ((u + 1) / 2 - 1)) =
      (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v := by
  obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
  have hsq : (1 : ℂ) - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) =
      ((Real.cos (x / 2) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (show 1 - Real.sin (x / 2) ^ 2 = Real.cos (x / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (x / 2)])
  rw [Complex.real_smul, Complex.ofReal_mul, hsq, ← ko_mul_sq_cpow_half_sub_one hc u,
    ← ko_mul_sq_cpow_half_sub_one hs v]
  ring

lemma ko_beta_parameter_pos {z : ℂ} (hz : -1 < z.re) : 0 < ((z + 1) / 2).re := by
  rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  linarith

lemma ko_halfAngle_integrable_and_beta (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v)
        volume 0 Real.pi ∧
      (∫ x in (0 : ℝ)..Real.pi, (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) =
        Complex.betaIntegral ((v + 1) / 2) ((u + 1) / 2) := by
  let f (x : ℝ) := Real.sin (x / 2) ^ 2
  let d (x : ℝ) := Real.sin (x / 2) * Real.cos (x / 2)
  let g (t : ℝ) := (t : ℂ) ^ ((v + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((u + 1) / 2 - 1)
  have hder (x : ℝ) : HasDerivAt f (d x) x := by
    convert! (((hasDerivAt_id x).div_const 2).sin.pow 2) using 1
    dsimp [d]
    ring
  have hc : ContinuousOn f (Set.uIcc 0 Real.pi) :=
    fun x _ ↦ (hder x).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioo (min 0 Real.pi) (max 0 Real.pi), HasDerivAt f (d x) x := fun x _ ↦ hder x
  have hp : ∀ x ∈ Set.Ioo (min 0 Real.pi) (max 0 Real.pi), 0 ≤ d x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    exact fun x hx ↦ mul_nonneg (ko_sin_cos_half_pos hx).1.le (ko_sin_cos_half_pos hx).2.le
  have he : Set.EqOn (fun x ↦ d x • (g ∘ f) x)
      (fun x ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) (Set.Ioo 0 Real.pi) :=
    fun _ hx ↦ ko_beta_pullback hx u v
  have h0 : f 0 = 0 := by simp [f]
  have hπ : f Real.pi = 1 := by simp [f]
  constructor
  · apply IntervalIntegrable.congr_uIoo _ (Set.uIoo_of_le Real.pi_pos.le ▸ he)
    apply (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hc hd hp).2
    rw [h0, hπ]
    exact Complex.betaIntegral_convergent (ko_beta_parameter_pos hv) (ko_beta_parameter_pos hu)
  · rw [← intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le he,
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hc hd hp, h0, hπ]
    rfl

/-- Integrability of `cos(x/2)^a sin(x/2)^b` on `[0, π]`. -/
lemma hJ_integrable {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b)
      volume 0 Real.pi :=
  (ko_halfAngle_integrable_and_beta a b ha hb).1

lemma integral_eq_hJ {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    ∫ x in (0 : ℝ)..Real.pi, (Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b =
      hJ a b :=
  integral_cos_half_cpow_mul_sin_half_cpow a b ha hb

lemma hJ_eq_betaIntegral {a b : ℂ} (ha : -1 < a.re) (hb : -1 < b.re) :
    hJ a b = Complex.betaIntegral ((b + 1) / 2) ((a + 1) / 2) := by
  rw [← integral_eq_hJ ha hb, (ko_halfAngle_integrable_and_beta a b ha hb).2]

/-- Sums of integrals over `[0, π]` agree when the integrands agree on `(0, π)`. -/
lemma sum_integral_eq_of_eqOn {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (F : ι → ℝ → ℂ) (G : κ → ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 Real.pi)
    (hG : ∀ j ∈ t, IntervalIntegrable (G j) volume 0 Real.pi)
    (h : ∀ x ∈ Set.Ioo 0 Real.pi, ∑ i ∈ s, F i x = ∑ j ∈ t, G j x) :
    ∑ i ∈ s, ∫ x in (0 : ℝ)..Real.pi, F i x = ∑ j ∈ t, ∫ x in (0 : ℝ)..Real.pi, G j x := by
  rw [← intervalIntegral.integral_finsetSum hF, ← intervalIntegral.integral_finsetSum hG]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le Real.pi_pos.le]
  exact fun x hx ↦ h x hx

lemma ofReal_cpow_add_natCast {c : ℝ} (hc : 0 < c) (a : ℂ) (n : ℕ) :
    (c : ℂ) ^ (a + n) = (c : ℂ) ^ a * (c : ℂ) ^ n := by
  rw [Complex.cpow_add _ _ (by exact_mod_cast hc.ne'), Complex.cpow_natCast]

lemma ofReal_cpow_add_two_mul {c : ℝ} (hc : 0 < c) (a : ℂ) (n : ℕ) :
    (c : ℂ) ^ (a + 2 * n) = (c : ℂ) ^ a * ((c : ℂ) ^ 2) ^ n := by
  rw [show a + 2 * (n : ℂ) = a + ((2 * n : ℕ) : ℂ) by push_cast; ring,
    ofReal_cpow_add_natCast hc, pow_mul]

lemma ofReal_cpow_sub_two_mul {c : ℝ} (hc : 0 < c) (a : ℂ) (n : ℕ) :
    (c : ℂ) ^ (a - 2 * n) = (c : ℂ) ^ a / ((c : ℂ) ^ 2) ^ n := by
  have h := ofReal_cpow_add_two_mul hc (a - 2 * n) n
  rw [sub_add_cancel] at h
  have hne : ((c : ℂ) ^ 2) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hc.ne'))
  rw [h, mul_div_cancel_right₀ _ hne]

lemma cos_half_sq_eq (x : ℝ) :
    (Real.cos (x / 2) : ℂ) ^ 2 = 1 - (Real.sin (x / 2) : ℂ) ^ 2 := by
  have := Real.sin_sq_add_cos_sq (x / 2)
  have h : (Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1)
  linear_combination h

lemma gB_natCast' (n k : ℕ) : gammaBinom n k = n.choose k := by
  unfold gammaBinom
  rcases le_or_gt k n with h | h
  · have e : (n : ℂ) - k + 1 = ((n - k : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub h]
    rw [e, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ h]
  · obtain ⟨d, rfl⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
    have e : (n : ℂ) - ((n + d + 1 : ℕ) : ℂ) + 1 = -(d : ℂ) := by
      push_cast; ring
    rw [e, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma gB_zero_right' {u : ℂ} (hu : -1 < u.re) : gammaBinom u 0 = 1 := by
  have h : Complex.Gamma (u + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [gammaBinom, Complex.Gamma_one, h]


lemma gammaBinom_symm (u v : ℂ) : gammaBinom u v = gammaBinom u (u - v) := by
  unfold gammaBinom
  rw [sub_sub_cancel, mul_comm]

lemma gammaBinom_self {z : ℂ} (hz : -1 < z.re) : gammaBinom z z = 1 := by
  rw [gammaBinom_symm, sub_self, gB_zero_right' hz]

lemma Gamma_ne_zero_of_re {z : ℂ} (hz : -1 < z.re) : Complex.Gamma (z + 1) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

lemma gammaBinom_half_ne_zero {z : ℂ} (hz : -1 < z.re) : gammaBinom z (z / 2) ≠ 0 := by
  unfold gammaBinom
  have h2 : -1 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have h3 : -1 < (z - z / 2).re := by
    rw [Complex.sub_re, Complex.div_ofNat_re]; linarith
  exact div_ne_zero (Gamma_ne_zero_of_re hz)
    (mul_ne_zero (Gamma_ne_zero_of_re h2) (Gamma_ne_zero_of_re h3))

lemma two_cpow_ne_zero (z : ℂ) : (2 : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; norm_num

lemma re_add_two_mul_natCast {a : ℂ} (ha : -1 < a.re) (n : ℕ) : -1 < (a + 2 * n).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma two_cpow_sub_natCast (z : ℂ) (n : ℕ) : (2 : ℂ) ^ (z - n) = (2 : ℂ) ^ z / 2 ^ n := by
  rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_natCast]

lemma two_cpow_add_natCast (z : ℂ) (n : ℕ) : (2 : ℂ) ^ (z + n) = (2 : ℂ) ^ z * 2 ^ n := by
  rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_natCast]

lemma pi_ne_zero' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

/-- **Master identity, half-angle form.** Integrating `∑ f(k) (1+t)^{p(k)} = ∑ g(k) t^{q(k)}` at
`t = -sin²(x/2)` against `cos(x/2)^a sin(x/2)^b`. -/
lemma master_half (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (a b : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) :
    ∑ k ∈ Icc s n, f k * hJ (a + 2 * p k) b =
      ∑ k ∈ Icc m r, (-1) ^ q k * g k * hJ a (b + 2 * q k) := by
  have eL : ∀ k ∈ Icc s n, f k * hJ (a + 2 * p k) b = ∫ x in (0 : ℝ)..Real.pi,
      f k * ((Real.cos (x / 2) : ℂ) ^ (a + 2 * p k) * (Real.sin (x / 2) : ℂ) ^ b) := by
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_eq_hJ (re_add_two_mul_natCast ha _) hb]
  have eR : ∀ k ∈ Icc m r, (-1) ^ q k * g k * hJ a (b + 2 * q k) = ∫ x in (0 : ℝ)..Real.pi,
      (-1) ^ q k * g k * ((Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ (b + 2 * q k)) := by
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_eq_hJ ha (re_add_two_mul_natCast hb _)]
  rw [sum_congr rfl eL, sum_congr rfl eR]
  apply sum_integral_eq_of_eqOn
  · exact fun k _ ↦ (hJ_integrable (re_add_two_mul_natCast ha _) hb).const_mul _
  · exact fun k _ ↦ (hJ_integrable ha (re_add_two_mul_natCast hb _)).const_mul _
  · intro x hx
    obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
    have h := hP (-(Real.sin (x / 2) : ℂ) ^ 2)
    calc ∑ k ∈ Icc s n,
          f k * ((Real.cos (x / 2) : ℂ) ^ (a + 2 * p k) * (Real.sin (x / 2) : ℂ) ^ b)
        = (∑ k ∈ Icc s n, f k * (1 + -(Real.sin (x / 2) : ℂ) ^ 2) ^ p k) *
            ((Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b) := by
          rw [sum_mul]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [ofReal_cpow_add_two_mul hc, ← sub_eq_add_neg, ← cos_half_sq_eq]
          ring
      _ = (∑ k ∈ Icc m r, g k * (-(Real.sin (x / 2) : ℂ) ^ 2) ^ q k) *
            ((Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b) := by rw [h]
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [ofReal_cpow_add_two_mul hs, neg_pow]
          ring

/-- **Master identity, general form.** Integrating `∑ f(k) (1+t)^{p(k)} = ∑ g(k) t^{q(k)}` at
`t = T(x)` against a weight `W(x)` over `[0, π]`, with each resulting integrand named. -/
lemma master_fun (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (T W : ℝ → ℂ) (FL FR : ℕ → ℝ → ℂ)
    (hFL : ∀ k ∈ Icc s n, IntervalIntegrable (FL k) volume 0 Real.pi)
    (hFR : ∀ k ∈ Icc m r, IntervalIntegrable (FR k) volume 0 Real.pi)
    (hL : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ k ∈ Icc s n, (1 + T x) ^ p k * W x = FL k x)
    (hR : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ k ∈ Icc m r, T x ^ q k * W x = FR k x) :
    ∑ k ∈ Icc s n, f k * ∫ x in (0 : ℝ)..Real.pi, FL k x =
      ∑ k ∈ Icc m r, g k * ∫ x in (0 : ℝ)..Real.pi, FR k x := by
  simp_rw [← intervalIntegral.integral_const_mul]
  apply sum_integral_eq_of_eqOn
  · exact fun k hk ↦ (hFL k hk).const_mul _
  · exact fun k hk ↦ (hFR k hk).const_mul _
  · intro x hx
    calc ∑ k ∈ Icc s n, f k * FL k x = (∑ k ∈ Icc s n, f k * (1 + T x) ^ p k) * W x := by
          rw [sum_mul]
          exact sum_congr rfl fun k hk ↦ by rw [← hL x hx k hk]; ring
      _ = (∑ k ∈ Icc m r, g k * T x ^ q k) * W x := by rw [hP]
      _ = _ := by
          rw [sum_mul]
          exact sum_congr rfl fun k hk ↦ by rw [← hR x hx k hk]; ring

lemma sin_cpow_eq_half {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (v : ℂ) :
    (Real.sin x : ℂ) ^ v =
      (2 : ℂ) ^ v * (Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ v := by
  obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
  have e : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hc.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hs.le]
  push_cast
  ring

lemma one_add_cos_eq_half (x : ℝ) :
    (1 + (Real.cos x : ℂ)) = 2 * (Real.cos (x / 2) : ℂ) ^ 2 := by
  have e : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [e]; push_cast; ring

lemma cos_eq_half (x : ℝ) :
    (Real.cos x : ℂ) = (Real.cos (x / 2) : ℂ) ^ 2 - (Real.sin (x / 2) : ℂ) ^ 2 := by
  have e : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  rw [e]; push_cast; ring

/-- Integral of `cos^m x sin^v x` together with its integrability. -/
lemma ko_K (m : ℕ) (v : ℂ) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v) volume 0
        Real.pi ∧
      ∫ x in (0 : ℝ)..Real.pi, (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v =
        if Even m then hJ m v else 0 := by
  set h : ℝ → ℂ := fun x ↦ (Real.cos x : ℂ) ^ m * (Real.sin x : ℂ) ^ v with hh
  have hm : -1 < (m : ℂ).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hg_int : IntervalIntegrable (fun y ↦ h (y / 2)) volume 0 Real.pi := by
    have := hJ_integrable hm hv
    simp only [Complex.cpow_natCast] at this
    exact this
  have hval : ∫ y in (0 : ℝ)..Real.pi, h (y / 2) = hJ m v := by
    rw [← integral_eq_hJ hm hv]
    simp only [hh, Complex.cpow_natCast]
  have h1 : IntervalIntegrable h volume 0 (Real.pi / 2) := by
    have := hg_int.comp_mul_left (c := 2)
    convert this using 1
    · ext x; simp only [hh]; congr 3 <;> ring_nf
    · simp
  have hleft : ∫ x in (0 : ℝ)..Real.pi / 2, h x = hJ m v / 2 := by
    rw [← hval, intervalIntegral.integral_comp_div (f := h) (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have hrefl : ∀ x, h (Real.pi - x) = (-1) ^ m * h x := by
    intro x
    simp only [hh]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
    ring
  have h2 : IntervalIntegrable h volume (Real.pi / 2) Real.pi := by
    have := (h1.comp_sub_left Real.pi).symm
    have e : (fun x ↦ h x) = fun x ↦ (-1) ^ m * h (Real.pi - x) := by
      ext x
      rw [hrefl, ← mul_assoc, ← mul_pow]
      simp
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at this
    rw [show h = fun x ↦ h x from rfl, e]
    exact this.const_mul _
  have hright : ∫ x in Real.pi / 2..Real.pi, h x = (-1) ^ m * hJ m v / 2 := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) h Real.pi
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at this
    rw [← this]
    simp only [hrefl]
    rw [intervalIntegral.integral_const_mul, hleft]
    ring
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hleft, hright]
  split_ifs with he
  · rw [he.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

/-- `(1 + cos x)^N sin^v x` in half-angle form, with integral and integrability. -/
lemma ko_L (N : ℕ) (v : ℂ) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (1 + (Real.cos x : ℂ)) ^ N * (Real.sin x : ℂ) ^ v) volume 0
        Real.pi ∧
      ∫ x in (0 : ℝ)..Real.pi, (1 + (Real.cos x : ℂ)) ^ N * (Real.sin x : ℂ) ^ v =
        2 ^ N * (2 : ℂ) ^ v * hJ (v + 2 * N) v := by
  have he : Set.EqOn (fun x : ℝ ↦ (1 + (Real.cos x : ℂ)) ^ N * (Real.sin x : ℂ) ^ v)
      (fun x ↦ 2 ^ N * (2 : ℂ) ^ v *
        ((Real.cos (x / 2) : ℂ) ^ (v + 2 * N) * (Real.sin (x / 2) : ℂ) ^ v))
      (Set.uIoo 0 Real.pi) := by
    rw [Set.uIoo_of_le Real.pi_pos.le]
    intro x hx
    obtain ⟨_, hc⟩ := ko_sin_cos_half_pos hx
    simp only
    rw [one_add_cos_eq_half, sin_cpow_eq_half hx, ofReal_cpow_add_two_mul hc, mul_pow]
    ring
  have hv2 := re_add_two_mul_natCast hv N
  refine ⟨((hJ_integrable hv2 hv).const_mul _).congr_uIoo he.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const_mul,
    integral_eq_hJ hv2 hv]

/-- A sum over `Icc m r` whose odd-index terms vanish, reindexed by its even indices. -/
lemma sum_Icc_eq_sum_even {M : Type*} [AddCommMonoid M] (m r : ℕ) (h : ℕ → M)
    (hodd : ∀ k ∈ Icc m r, Odd k → h k = 0) :
    ∑ k ∈ Icc m r, h k = ∑ j ∈ Icc ((m + 1) / 2) (r / 2), h (2 * j) := by
  rw [← sum_filter_of_ne (p := Even) (fun k hk hne ↦ by
    by_contra he; exact hne (hodd k hk (Nat.not_even_iff_odd.mp he)))]
  have : (Icc m r).filter Even = (Icc ((m + 1) / 2) (r / 2)).image (2 * ·) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      exact ⟨j, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  rw [this, sum_image (fun a _ b _ hab ↦ by simpa using hab)]

/-- A sum over `Icc m r` whose even-index terms vanish, reindexed by its odd indices. -/
lemma sum_Icc_eq_sum_odd {M : Type*} [AddCommMonoid M] (m r : ℕ) (h : ℕ → M)
    (heven : ∀ k ∈ Icc m r, Even k → h k = 0) :
    ∑ k ∈ Icc m r, h k = ∑ j ∈ Icc ((m + 2) / 2) ((r + 1) / 2), h (2 * j - 1) := by
  rw [← sum_filter_of_ne (p := Odd) (fun k hk hne ↦ by
    by_contra he; exact hne (heven k hk (Nat.not_odd_iff_even.mp he)))]
  have : (Icc m r).filter Odd = (Icc ((m + 2) / 2) ((r + 1) / 2)).image (2 * · - 1) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
  rw [this, sum_image (fun a ha b hb hab ↦ by
    simp at ha hb hab; omega)]

lemma range_eq_Icc_zero (n : ℕ) : range (n + 1) = Icc 0 n := by
  ext k; simp only [mem_range, mem_Icc]; omega

lemma L_eq (N : ℕ) (v : ℂ) :
    2 ^ N * (2 : ℂ) ^ v * hJ (v + 2 * N) v =
      ((2 : ℂ) ^ (-v) * Real.pi * gammaBinom v (v / 2)) *
        (1 / 2 ^ N * gammaBinom (2 * N + v) ((2 * N + v) / 2) *
          (gammaBinom (N + v) (v / 2))⁻¹) := by
  unfold hJ
  rw [show -(v + 2 * (N : ℂ)) - v = (-v + -v) - ((2 * N : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast, Complex.cpow_add _ _ two_ne_zero,
    show v + 2 * (N : ℂ) = 2 * N + v by ring,
    show (2 * (N : ℂ) + v + v) / 2 = N + v by ring,
    gammaBinom_symm ((N : ℂ) + v) ((2 * N + v) / 2),
    show (N : ℂ) + v - (2 * N + v) / 2 = v / 2 by ring, Complex.cpow_neg]
  have h2 : (2 : ℂ) ^ v ≠ 0 := two_cpow_ne_zero v
  field_simp
  ring

lemma K_eq (N : ℕ) (v : ℂ) :
    hJ N v = ((2 : ℂ) ^ (-v) * Real.pi * gammaBinom v (v / 2)) *
      (1 / 2 ^ N * gammaBinom N ((N : ℂ) / 2) * (gammaBinom ((N + v) / 2) (v / 2))⁻¹) := by
  unfold hJ
  rw [show -(N : ℂ) - v = -v - (N : ℂ) by ring, two_cpow_sub_natCast,
    gammaBinom_symm (((N : ℂ) + v) / 2) ((N : ℂ) / 2),
    show ((N : ℂ) + v) / 2 - N / 2 = v / 2 by ring]
  field_simp

lemma c_ne_zero {v : ℂ} (hv : -1 < v.re) :
    (2 : ℂ) ^ (-v) * Real.pi * gammaBinom v (v / 2) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero') (gammaBinom_half_ne_zero hv)

/-- **Master identity, full-angle form.** Integrating at `t = cos x` against `sin^v x`. -/
lemma master_cos (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n, f k * (2 ^ p k * (2 : ℂ) ^ v * hJ (v + 2 * p k) v) =
      ∑ k ∈ Icc m r, g k * (if Even (q k) then hJ (q k) v else 0) := by
  have := master_fun s n m r f g p q hP (fun x ↦ (Real.cos x : ℂ)) (fun x ↦ (Real.sin x : ℂ) ^ v)
    (fun k x ↦ (1 + (Real.cos x : ℂ)) ^ p k * (Real.sin x : ℂ) ^ v)
    (fun k x ↦ (Real.cos x : ℂ) ^ q k * (Real.sin x : ℂ) ^ v)
    (fun k _ ↦ (ko_L (p k) v hv).1) (fun k _ ↦ (ko_K (q k) v hv).1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  simpa only [(ko_L _ v hv).2, (ko_K _ v hv).2] using this

/-- **Master identity, full-angle form, reflected.** Integrating at `t = -(1 + cos x)`. -/
lemma master_negcos (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n, f k * ((-1) ^ p k * (if Even (p k) then hJ (p k) v else 0)) =
      ∑ k ∈ Icc m r, g k * ((-1) ^ q k * (2 ^ q k * (2 : ℂ) ^ v * hJ (v + 2 * q k) v)) := by
  have hL : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ k ∈ Icc s n,
      (1 + -(1 + (Real.cos x : ℂ))) ^ p k * (Real.sin x : ℂ) ^ v =
        (-1) ^ p k * ((Real.cos x : ℂ) ^ p k * (Real.sin x : ℂ) ^ v) := by
    intro x _ k _
    rw [show 1 + -(1 + (Real.cos x : ℂ)) = -1 * Real.cos x by ring, mul_pow]
    ring
  have hR : ∀ x ∈ Set.Ioo 0 Real.pi, ∀ k ∈ Icc m r,
      (-(1 + (Real.cos x : ℂ))) ^ q k * (Real.sin x : ℂ) ^ v =
        (-1) ^ q k * ((1 + (Real.cos x : ℂ)) ^ q k * (Real.sin x : ℂ) ^ v) := by
    intro x _ k _
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have := master_fun s n m r f g p q hP (fun x ↦ -(1 + (Real.cos x : ℂ)))
    (fun x ↦ (Real.sin x : ℂ) ^ v)
    (fun k x ↦ (-1) ^ p k * ((Real.cos x : ℂ) ^ p k * (Real.sin x : ℂ) ^ v))
    (fun k x ↦ (-1) ^ q k * ((1 + (Real.cos x : ℂ)) ^ q k * (Real.sin x : ℂ) ^ v))
    (fun k _ ↦ (ko_K (p k) v hv).1.const_mul _) (fun k _ ↦ (ko_L (q k) v hv).1.const_mul _)
    hL hR
  simpa only [intervalIntegral.integral_const_mul, (ko_L _ v hv).2, (ko_K _ v hv).2] using this

lemma gB_symm_half (a b : ℂ) :
    gammaBinom ((a + b) / 2) (a / 2) = gammaBinom ((a + b) / 2) (b / 2) := by
  rw [gammaBinom_symm, show (a + b) / 2 - a / 2 = b / 2 by ring]

lemma gB_central_nat (k : ℕ) :
    gammaBinom (2 * (k : ℂ)) (2 * (k : ℂ) / 2) = ((2 * k).choose k : ℂ) := by
  rw [show 2 * (k : ℂ) / 2 = k by ring, ← gB_natCast']
  push_cast
  rfl

lemma gB_natCast_half_of_even {N : ℕ} (h : Even N) :
    gammaBinom (N : ℂ) ((N : ℂ) / 2) = (N.choose (N / 2) : ℂ) := by
  obtain ⟨j, rfl⟩ := h
  rw [show j + j = 2 * j by ring, show 2 * j / 2 = j by omega]
  push_cast
  exact gB_central_nat j

lemma re_ofReal_gt {v : ℝ} (hv : -1 < v) : -1 < (v : ℂ).re := by simpa using hv

/-- `∑ (-1)^k C(n,k) (1+t)^k = (-t)^n`, in the form used by the master identities. -/
lemma sum_neg_one_pow_choose_one_add_pow (n : ℕ) (t : ℂ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ k = (-1) ^ n * t ^ n := by
  calc ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ k
      = ∑ k ∈ range (n + 1), (-(1 + t)) ^ k * 1 ^ (n - k) * (n.choose k : ℂ) :=
        sum_congr rfl fun k _ ↦ by rw [show -(1 + t) = -1 * (1 + t) by ring, mul_pow, one_pow]; ring
    _ = (-(1 + t) + 1) ^ n := (add_pow _ _ _).symm
    _ = (-1) ^ n * t ^ n := by rw [show -(1 + t) + 1 = -1 * t by ring, mul_pow]


lemma hJ_symm (a b : ℂ) : hJ a b = hJ b a := by
  unfold hJ
  rw [show -a - b = -b - a by ring, gB_symm_half a b, add_comm a b]
  ring

lemma re_two_mul_add_one {x : ℂ} (hx : -1 < x.re) : -1 < (2 * x + 1).re := by
  simp; linarith

lemma ne_zero_of_re {x : ℂ} (hx : -1 < x.re) : x + 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- Reciprocal generalized binomial as a half-angle integral. -/
lemma inv_gB_eq_hJ {x y : ℂ} (hx : -1 < x.re) (hy : -1 < y.re) (N : ℕ) :
    (gammaBinom (N + x + y + 1) (x + 1))⁻¹ = (x + 1) * hJ (2 * y + 1 + 2 * N) (2 * x + 1) := by
  have hyN : -1 < (2 * y + 1 + 2 * N).re := re_add_two_mul_natCast (re_two_mul_add_one hy) N
  rw [hJ_eq_betaIntegral hyN (re_two_mul_add_one hx),
    show (2 * x + 1 + 1) / 2 = x + 1 by ring, show (2 * y + 1 + 2 * N + 1) / 2 = y + 1 + N by ring,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith)]
  unfold gammaBinom
  rw [inv_div, show (N : ℂ) + x + y + 1 + 1 = x + 1 + (y + 1 + N) by ring,
    show (N : ℂ) + x + y + 1 - (x + 1) + 1 = y + 1 + N by ring,
    Complex.Gamma_add_one (x + 1) (ne_zero_of_re hx)]
  ring

/-- **Master identity at `t = -1/sin²(x/2)`.** -/
lemma master_negInvS (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (A B : ℂ) (hA : -1 < A.re) (hp : ∀ k ∈ Icc s n, -1 < (B - 2 * p k).re)
    (hq : ∀ k ∈ Icc m r, -1 < (B - 2 * q k).re) :
    ∑ k ∈ Icc s n, f k * ((-1) ^ p k * hJ (A + 2 * p k) (B - 2 * p k)) =
      ∑ k ∈ Icc m r, g k * ((-1) ^ q k * hJ A (B - 2 * q k)) := by
  have := master_fun s n m r f g p q hP (fun x ↦ -(1 / (Real.sin (x / 2) : ℂ) ^ 2))
    (fun x ↦ (Real.cos (x / 2) : ℂ) ^ A * (Real.sin (x / 2) : ℂ) ^ B)
    (fun k x ↦ (-1) ^ p k * ((Real.cos (x / 2) : ℂ) ^ (A + 2 * p k) *
      (Real.sin (x / 2) : ℂ) ^ (B - 2 * p k)))
    (fun k x ↦ (-1) ^ q k * ((Real.cos (x / 2) : ℂ) ^ A * (Real.sin (x / 2) : ℂ) ^ (B - 2 * q k)))
    (fun k hk ↦ (hJ_integrable (re_add_two_mul_natCast hA _) (hp k hk)).const_mul _)
    (fun k hk ↦ (hJ_integrable hA (hq k hk)).const_mul _)
    (fun x hx k _ ↦ by
      obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
      have hs0 : (Real.sin (x / 2) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have e : 1 + -(1 / (Real.sin (x / 2) : ℂ) ^ 2) =
          -1 * ((Real.cos (x / 2) : ℂ) ^ 2 / (Real.sin (x / 2) : ℂ) ^ 2) := by
        rw [cos_half_sq_eq]; field_simp; ring
      rw [e, mul_pow, div_pow, ofReal_cpow_add_two_mul hc, ofReal_cpow_sub_two_mul hs]
      ring)
    (fun x hx k _ ↦ by
      obtain ⟨hs, _⟩ := ko_sin_cos_half_pos hx
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, one_pow, ofReal_cpow_sub_two_mul hs]
      ring)
  have eL : ∀ k ∈ Icc s n, f k * ∫ x in (0 : ℝ)..Real.pi, (-1) ^ p k *
      ((Real.cos (x / 2) : ℂ) ^ (A + 2 * p k) * (Real.sin (x / 2) : ℂ) ^ (B - 2 * p k)) =
      f k * ((-1) ^ p k * hJ (A + 2 * p k) (B - 2 * p k)) := fun k hk ↦ by
    rw [intervalIntegral.integral_const_mul, integral_eq_hJ (re_add_two_mul_natCast hA _) (hp k hk)]
  have eR : ∀ k ∈ Icc m r, g k * ∫ x in (0 : ℝ)..Real.pi, (-1) ^ q k *
      ((Real.cos (x / 2) : ℂ) ^ A * (Real.sin (x / 2) : ℂ) ^ (B - 2 * q k)) =
      g k * ((-1) ^ q k * hJ A (B - 2 * q k)) := fun k hk ↦ by
    rw [intervalIntegral.integral_const_mul, integral_eq_hJ hA (hq k hk)]
  rw [sum_congr rfl eL, sum_congr rfl eR] at this
  exact this

lemma gB_symm_k (k : ℕ) (v : ℂ) :
    gammaBinom ((2 * (k : ℂ) + v) / 2) k = gammaBinom ((2 * (k : ℂ) + v) / 2) (v / 2) := by
  rw [← gB_symm_half, show 2 * (k : ℂ) / 2 = k by ring]

/-- `∑ (-1)^{n-k} C(n,k) (1-x)^{n-k} (1+t)^k = ∑ C(n,k) x^{n-k} t^k`, both being `(t+x)^n`. -/
lemma poly_id_one_sub (n : ℕ) (x t : ℂ) :
    ∑ k ∈ Icc 0 n, (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * x ^ (n - k) * t ^ k := by
  rw [← range_eq_Icc_zero]
  calc ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) * (1 + t) ^ k
      = ((1 + t) + (-(1 - x))) ^ n := by
        rw [add_pow]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show -(1 - x) = -1 * (1 - x) by ring, mul_pow]
        ring
    _ = (t + x) ^ n := by ring
    _ = _ := by
        rw [add_pow]
        exact sum_congr rfl fun k _ ↦ by ring

lemma gB_v2_a (k : ℕ) :
    gammaBinom (2 * (k : ℂ) + 2) ((2 * (k : ℂ) + 2) / 2) = ((2 * (k + 1)).choose (k + 1) : ℂ) := by
  rw [show 2 * (k : ℂ) + 2 = ((2 * (k + 1) : ℕ) : ℂ) by push_cast; ring,
    show ((2 * (k + 1) : ℕ) : ℂ) / 2 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, gB_natCast']

lemma gB_v2_b (k : ℕ) : gammaBinom ((k : ℂ) + 2) (2 / 2) = (k : ℂ) + 2 := by
  rw [show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring,
    show (2 : ℂ) / 2 = ((1 : ℕ) : ℂ) by norm_num, gB_natCast', Nat.choose_one_right]

lemma gB_v2_c (k : ℕ) : gammaBinom ((2 * (k : ℂ) + 2) / 2) k = (k : ℂ) + 1 := by
  rw [show (2 * (k : ℂ) + 2) / 2 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, gB_natCast',
    Nat.choose_succ_self_right]
  push_cast; ring

lemma catalan_succ_eq (k : ℕ) :
    (catalan (k + 1) : ℂ) = ((2 * (k + 1)).choose (k + 1) : ℂ) / ((k : ℂ) + 2) := by
  have h := succ_mul_catalan_eq_centralBinom (k + 1)
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℂ) + 2) * (catalan (k + 1) : ℂ) = ((2 * (k + 1)).choose (k + 1) : ℂ) := by
    rw [← h]; push_cast; ring
  have hk : (k : ℂ) + 2 ≠ 0 := by norm_cast
  rw [← h']; field_simp

lemma catalan_eq (k : ℕ) : (catalan k : ℂ) = ((2 * k).choose k : ℂ) / ((k : ℂ) + 1) := by
  have h := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℂ) + 1) * (catalan k : ℂ) = ((2 * k).choose k : ℂ) := by
    rw [← h]; push_cast; ring
  have hk : (k : ℂ) + 1 ≠ 0 := by norm_cast
  rw [← h']; field_simp

lemma choose_succ_central_eq (k : ℕ) :
    ((2 * (k + 1)).choose (k + 1) : ℂ) = 2 * (2 * k + 1) * (catalan k : ℂ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom k, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℂ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℂ) =
      ((k : ℂ) + 1) * (2 * (2 * k + 1) * (catalan k : ℂ)) := by
    exact_mod_cast (show (k + 1) * (2 * (k + 1)).choose (k + 1) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) by rw [h]; ring)
  exact mul_left_cancel₀ (by norm_cast) h'

lemma gB_succ_succ {z w : ℂ} (hz : z + 1 ≠ 0) (hw : w + 1 ≠ 0) :
    gammaBinom (z + 1) (w + 1) = (z + 1) / (w + 1) * gammaBinom z w := by
  unfold gammaBinom
  rw [Complex.Gamma_add_one _ hz, Complex.Gamma_add_one _ hw,
    show z + 1 - (w + 1) + 1 = z - w + 1 by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

lemma gB_succ_left {z w : ℂ} (hz : z + 1 ≠ 0) (hzw : z - w + 1 ≠ 0) :
    gammaBinom (z + 1) w = (z + 1) / (z - w + 1) * gammaBinom z w := by
  unfold gammaBinom
  rw [Complex.Gamma_add_one _ hz, show z + 1 - w + 1 = z - w + 1 + 1 by ring,
    Complex.Gamma_add_one _ hzw]
  simp only [div_eq_mul_inv, mul_inv]; ring

lemma choose_central_succ (j : ℕ) :
    ((2 * (j + 1)).choose (j + 1) : ℂ) * ((j : ℂ) + 1) =
      2 * (2 * j + 1) * ((2 * j).choose j : ℂ) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast (show (2 * (j + 1)).choose (j + 1) * (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j
    by rw [mul_comm, h])

lemma gB_half_j (j : ℕ) :
    gammaBinom ((j : ℂ) + 1 / 2) j = (2 * j + 1) * ((2 * j).choose j : ℂ) / 4 ^ j := by
  induction j with
  | zero => norm_num; exact gB_zero_right' (by norm_num)
  | succ j ih =>
    have h1 : (j : ℂ) + 1 / 2 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
      linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have h2 : (j : ℂ) + 1 ≠ 0 := by norm_cast
    rw [show ((j + 1 : ℕ) : ℂ) + 1 / 2 = (j : ℂ) + 1 / 2 + 1 by push_cast; ring,
      show ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 by push_cast; ring, gB_succ_succ h1 h2, ih]
    have hc := choose_central_succ j
    have h4 : (4 : ℂ) ^ (j + 1) = 4 ^ j * 4 := pow_succ _ _
    rw [h4]
    have : ((2 * (j + 1)).choose (j + 1) : ℂ) =
        2 * (2 * j + 1) * ((2 * j).choose j : ℂ) / (j + 1) := by
      rw [← hc]; field_simp
    rw [this]
    field_simp
    ring

lemma gB_E (N : ℕ) :
    gammaBinom (2 * (N : ℂ) + 1) ((2 * (N : ℂ) + 1) / 2) * (gammaBinom ((N : ℂ) + 1) (1 / 2))⁻¹ =
      4 ^ N / ((N : ℂ) + 1) := by
  induction N with
  | zero =>
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, pow_zero]
    have := gammaBinom_half_ne_zero (z := 1) (by norm_num)
    field_simp
  | succ N ih =>
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have a1 : (2 * (N : ℂ) + 2) + 1 ≠ 0 := by norm_cast
    have a2 : (N : ℂ) + 1 / 2 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have a3 : (2 * (N : ℂ) + 1) + 1 ≠ 0 := by norm_cast
    have a4 : (2 * (N : ℂ) + 1) - ((N : ℂ) + 1 / 2) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have a5 : (N : ℂ) + 1 + 1 ≠ 0 := by norm_cast
    have a6 : (N : ℂ) + 1 - 1 / 2 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have e1 : gammaBinom (2 * ((N + 1 : ℕ) : ℂ) + 1) ((2 * ((N + 1 : ℕ) : ℂ) + 1) / 2) =
        (2 * N + 3) / (N + 3 / 2) * ((2 * N + 2) / (N + 3 / 2)) *
          gammaBinom (2 * (N : ℂ) + 1) ((2 * (N : ℂ) + 1) / 2) := by
      rw [show 2 * ((N + 1 : ℕ) : ℂ) + 1 = (2 * N + 2) + 1 by push_cast; ring,
        show ((2 * N + 2) + 1) / 2 = ((N : ℂ) + 1 / 2) + 1 by ring, gB_succ_succ a1 a2,
        show (2 * (N : ℂ) + 2) = (2 * N + 1) + 1 by ring, gB_succ_left a3 a4,
        show (2 * (N : ℂ) + 1) / 2 = N + 1 / 2 by ring]
      ring_nf
    have e2 : gammaBinom (((N + 1 : ℕ) : ℂ) + 1) (1 / 2) =
        (N + 2) / (N + 3 / 2) * gammaBinom ((N : ℂ) + 1) (1 / 2) := by
      rw [show ((N + 1 : ℕ) : ℂ) + 1 = ((N : ℂ) + 1) + 1 by push_cast; ring, gB_succ_left a5 a6]
      ring_nf
    have b1 : (N : ℂ) + 3 / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have b2 : (N : ℂ) + 2 ≠ 0 := by norm_cast
    have b3 : (N : ℂ) + 1 ≠ 0 := by norm_cast
    have b4 : 2 * (N : ℂ) + 3 ≠ 0 := by norm_cast
    rw [e1, e2, mul_inv]
    calc _ = (2 * N + 3) / (N + 3 / 2) * ((2 * N + 2) / (N + 3 / 2)) / ((N + 2) / (N + 3 / 2)) *
          (gammaBinom (2 * (N : ℂ) + 1) ((2 * (N : ℂ) + 1) / 2) *
            (gammaBinom ((N : ℂ) + 1) (1 / 2))⁻¹) := by ring
      _ = _ := by
          rw [ih]; push_cast; field_simp; ring

lemma gB_F (J : ℕ) :
    gammaBinom (2 * (J : ℂ)) (2 * (J : ℂ) / 2) *
        (gammaBinom ((2 * (J : ℂ) + 1) / 2) (2 * (J : ℂ) / 2))⁻¹ =
      4 ^ J / (2 * ((J : ℕ) : ℂ) + 1) := by
  rw [gB_central_nat, show 2 * (J : ℂ) / 2 = J by ring,
    show (2 * (J : ℂ) + 1) / 2 = J + 1 / 2 by ring,
    gB_half_j]
  have h1 : ((2 * J).choose J : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : 2 * (J : ℂ) + 1 ≠ 0 := by norm_cast
  field_simp

lemma hJ_shift_a (u v : ℂ) (j : ℕ) :
    hJ (2 * (u - j) + v) v = 2 ^ (-2 * u - 2 * v) * Real.pi * gammaBinom v (v / 2) *
      (2 ^ (2 * j) * gammaBinom (2 * (u - j) + v) ((2 * (u - j) + v) / 2) *
        (gammaBinom (u - j + v) (v / 2))⁻¹) := by
  unfold hJ
  rw [show -(2 * (u - j) + v) - v = (-2 * u - 2 * v) + ((2 * j : ℕ) : ℂ) by push_cast; ring,
    two_cpow_add_natCast, gB_symm_half, show (2 * (u - j) + v + v) / 2 = u - j + v by ring]
  ring

lemma hJ_shift_b (u v : ℂ) (j : ℕ) :
    hJ (2 * (u - j) + v) (2 * j + v) = 2 ^ (-2 * u - 2 * v) * Real.pi *
      (gammaBinom (2 * (u - j) + v) ((2 * (u - j) + v) / 2) *
        gammaBinom (2 * j + v) ((2 * j + v) / 2) *
        (gammaBinom (u + v) ((2 * j + v) / 2))⁻¹) := by
  unfold hJ
  rw [show -(2 * (u - j) + v) - (2 * j + v) = -2 * u - 2 * v by ring, gB_symm_half,
    show (2 * (u - j) + v + (2 * j + v)) / 2 = u + v by ring]
  ring

/-- The shift identity behind both shifted master theorems:
`∑ f(k) (1+t)^{p(k)} = ∑ g(k) t^{q(k)}` gives
`∑ (-1)^p f hJ(2(u-p)+v, 2p+v) = ∑ (-1)^q g hJ(2(u-q)+v, v)` and
`∑ f hJ(2(u-p)+v, v) = ∑ g hJ(2(u-q)+v, 2q+v)`. -/
lemma shift_core (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc s n, (-1) ^ p k * f k * hJ (2 * (u - p k) + v) (2 * p k + v) =
      ∑ k ∈ Icc m r, (-1) ^ q k * g k * hJ (2 * (u - q k) + v) v := by
  have := master_negInvS s n m r f g p q hP v (2 * u + v) hv
    (fun k hk ↦ by convert hp k hk using 2; ring) (fun k hk ↦ by convert hq k hk using 2; ring)
  have eL : ∀ k ∈ Icc s n, f k * ((-1) ^ p k * hJ (v + 2 * p k) (2 * u + v - 2 * p k)) =
      (-1) ^ p k * f k * hJ (2 * (u - p k) + v) (2 * p k + v) := fun k _ ↦ by
    rw [hJ_symm, show 2 * u + v - 2 * (p k : ℂ) = 2 * (u - p k) + v by ring,
      show v + 2 * (p k : ℂ) = 2 * p k + v by ring]
    ring
  have eR : ∀ k ∈ Icc m r, g k * ((-1) ^ q k * hJ v (2 * u + v - 2 * q k)) =
      (-1) ^ q k * g k * hJ (2 * (u - q k) + v) v := fun k _ ↦ by
    rw [hJ_symm, show 2 * u + v - 2 * (q k : ℂ) = 2 * (u - q k) + v by ring]
    ring
  rwa [sum_congr rfl eL, sum_congr rfl eR] at this

lemma shift_core' (s n m r : ℕ) (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc m r, g k * hJ (2 * (u - q k) + v) (2 * q k + v) =
      ∑ k ∈ Icc s n, f k * hJ (2 * (u - p k) + v) v := by
  have hP' : ∀ t : ℂ, ∑ k ∈ Icc m r, (-1) ^ q k * g k * (1 + t) ^ q k =
      ∑ k ∈ Icc s n, (-1) ^ p k * f k * t ^ p k := by
    intro t
    have h := hP (-1 - t)
    have eL : ∀ k ∈ Icc s n, f k * (1 + (-1 - t)) ^ p k = (-1) ^ p k * f k * t ^ p k :=
      fun k _ ↦ by rw [show 1 + (-1 - t) = -1 * t by ring, mul_pow]; ring
    have eR : ∀ k ∈ Icc m r, g k * (-1 - t) ^ q k = (-1) ^ q k * g k * (1 + t) ^ q k :=
      fun k _ ↦ by rw [show -1 - t = -1 * (1 + t) by ring, mul_pow]; ring
    rw [sum_congr rfl eL, sum_congr rfl eR] at h
    exact h.symm
  have := shift_core m r s n _ _ q p hP' u v hv hq hp
  have eL : ∀ k ∈ Icc m r, (-1) ^ q k * ((-1) ^ q k * g k) * hJ (2 * (u - q k) + v) (2 * q k + v)
      = g k * hJ (2 * (u - q k) + v) (2 * q k + v) := fun k _ ↦ by
    rw [← mul_assoc, ← mul_pow]; norm_num
  have eR : ∀ k ∈ Icc s n, (-1) ^ p k * ((-1) ^ p k * f k) * hJ (2 * (u - p k) + v) v
      = f k * hJ (2 * (u - p k) + v) v := fun k _ ↦ by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rwa [sum_congr rfl eL, sum_congr rfl eR] at this

/-- Integrating `∑ σ^k C(n,k) cos^{2k}(x/2) sin^{2n-2k}(x/2) = (σ cos²(x/2) + sin²(x/2))^n`
against `cos^v(x/2) sin^v(x/2)`. -/
lemma conv_int (n : ℕ) (v σ : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1), σ ^ k * (n.choose k : ℂ) * hJ (2 * k + v) (2 * n - 2 * k + v) =
      ∫ x in (0 : ℝ)..Real.pi, (σ * (Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2) ^ n *
        ((Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ v) := by
  have ha : ∀ k ∈ range (n + 1), -1 < (2 * (k : ℂ) + v).re := fun k _ ↦ by
    have := re_add_two_mul_natCast hv k
    rwa [add_comm] at this
  have hb : ∀ k ∈ range (n + 1), 2 * (n : ℂ) - 2 * k + v = v + 2 * ((n - k : ℕ) : ℂ) :=
    fun k hk ↦ by
      rw [Nat.cast_sub (by rw [mem_range] at hk; omega)]
      ring
  have eL : ∀ k ∈ range (n + 1), σ ^ k * (n.choose k : ℂ) * hJ (2 * k + v) (2 * n - 2 * k + v) =
      ∫ x in (0 : ℝ)..Real.pi, σ ^ k * (n.choose k : ℂ) *
        ((Real.cos (x / 2) : ℂ) ^ (2 * (k : ℂ) + v) *
          (Real.sin (x / 2) : ℂ) ^ (2 * (n : ℂ) - 2 * k + v)) := by
    intro k hk
    rw [intervalIntegral.integral_const_mul, hb k hk,
      integral_eq_hJ (ha k hk) (re_add_two_mul_natCast hv _)]
  have hI : ∀ k ∈ range (n + 1), IntervalIntegrable (fun x : ℝ ↦ σ ^ k * (n.choose k : ℂ) *
      ((Real.cos (x / 2) : ℂ) ^ (2 * (k : ℂ) + v) *
        (Real.sin (x / 2) : ℂ) ^ (2 * (n : ℂ) - 2 * k + v))) volume 0 Real.pi := by
    intro k hk
    rw [hb k hk]
    exact (hJ_integrable (ha k hk) (re_add_two_mul_natCast hv _)).const_mul _
  rw [sum_congr rfl eL, ← intervalIntegral.integral_finsetSum hI]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le Real.pi_pos.le]
  intro x hx
  obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
  dsimp only
  rw [add_pow, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hb k hk, ofReal_cpow_add_two_mul hs, show 2 * (k : ℂ) + v = v + 2 * k by ring,
    ofReal_cpow_add_two_mul hc, mul_pow]
  ring

lemma hJ_conv (n k : ℕ) (v : ℂ) :
    hJ (2 * k + v) (2 * n - 2 * k + v) = 2 ^ (-2 * v) * Real.pi / 2 ^ (2 * n) *
      (gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
        (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹) := by
  unfold hJ
  rw [show -(2 * (k : ℂ) + v) - (2 * n - 2 * k + v) = -2 * v - ((2 * n : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast, show (2 * (k : ℂ) + v + (2 * n - 2 * k + v)) / 2 = n + v by ring]
  ring

lemma hJ_self {v : ℂ} (hv : -1 < v.re) :
    hJ v v = 2 ^ (-2 * v) * Real.pi * gammaBinom v (v / 2) := by
  unfold hJ
  rw [show (v + v) / 2 = v by ring, show -v - v = -2 * v by ring,
    mul_inv_cancel_right₀ (gammaBinom_half_ne_zero hv)]

/-- **Simons' identity**, from the reflection symmetry of the shifted Legendre polynomial. -/
lemma simons_poly (n : ℕ) (t : ℂ) :
    ∑ k ∈ Icc 0 n, (-1) ^ (n - k) * (n.choose k : ℂ) * ((n + k).choose k : ℂ) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * ((n + k).choose k : ℂ) * t ^ k := by
  have h := Polynomial.shiftedLegendre_eval_symm n (-t)
  simp only [Polynomial.shiftedLegendre, map_sum, Polynomial.aeval_C,
    map_mul, map_pow, Polynomial.aeval_X] at h
  simp only [eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  rw [← range_eq_Icc_zero]
  have hL : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((n + k).choose n : ℂ) *
      (-t) ^ k = (n.choose k : ℂ) * ((n + k).choose k : ℂ) * t ^ k := by
    intro k _
    rw [Nat.choose_symm_add, neg_eq_neg_one_mul t, mul_pow]
    have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((n.choose k : ℂ) * ((n + k).choose k : ℂ) * t ^ k) * h2
  have hR : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ n * ((-1) ^ k * (n.choose k : ℂ) *
      ((n + k).choose n : ℂ) * (1 - -t) ^ k) =
      (-1) ^ (n - k) * (n.choose k : ℂ) * ((n + k).choose k : ℂ) * (1 + t) ^ k := by
    intro k hk
    rw [Nat.choose_symm_add, sub_neg_eq_add]
    have e : (-1 : ℂ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by rw [mem_range] at hk; omega)]
    have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e]
    linear_combination ((-1) ^ (n - k) * (n.choose k : ℂ) * ((n + k).choose k : ℂ) *
      (1 + t) ^ k) * h2
  rw [sum_congr rfl hL, mul_sum, sum_congr rfl hR] at h
  exact h.symm

/-- Termwise integration of a pointwise identity between `cos^α(x/2) sin^β(x/2)` sums. -/
lemma hJ_sum_eq {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (α β : ι → ℕ) (γ δ : κ → ℕ) (v w : ℂ) (hv : -1 < v.re) (hw : -1 < w.re)
    (h : ∀ x ∈ Set.Ioo 0 Real.pi,
      ∑ i ∈ S, a i * (Real.cos (x / 2) : ℂ) ^ α i * (Real.sin (x / 2) : ℂ) ^ β i =
        ∑ j ∈ T, b j * (Real.cos (x / 2) : ℂ) ^ γ j * (Real.sin (x / 2) : ℂ) ^ δ j) :
    ∑ i ∈ S, a i * hJ (v + α i) (w + β i) = ∑ j ∈ T, b j * hJ (v + γ j) (w + δ j) := by
  have hr : ∀ u : ℂ, -1 < u.re → ∀ m : ℕ, -1 < (u + m).re := fun u hu m ↦ by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have eL : ∀ i ∈ S, a i * hJ (v + α i) (w + β i) = ∫ x in (0 : ℝ)..Real.pi,
      a i * ((Real.cos (x / 2) : ℂ) ^ (v + α i) * (Real.sin (x / 2) : ℂ) ^ (w + β i)) :=
    fun i _ ↦ by rw [intervalIntegral.integral_const_mul, integral_eq_hJ (hr v hv _) (hr w hw _)]
  have eR : ∀ j ∈ T, b j * hJ (v + γ j) (w + δ j) = ∫ x in (0 : ℝ)..Real.pi,
      b j * ((Real.cos (x / 2) : ℂ) ^ (v + γ j) * (Real.sin (x / 2) : ℂ) ^ (w + δ j)) :=
    fun j _ ↦ by rw [intervalIntegral.integral_const_mul, integral_eq_hJ (hr v hv _) (hr w hw _)]
  rw [sum_congr rfl eL, sum_congr rfl eR]
  apply sum_integral_eq_of_eqOn
  · exact fun i _ ↦ (hJ_integrable (hr v hv _) (hr w hw _)).const_mul _
  · exact fun j _ ↦ (hJ_integrable (hr v hv _) (hr w hw _)).const_mul _
  · intro x hx
    obtain ⟨hs, hc⟩ := ko_sin_cos_half_pos hx
    have hx' := h x hx
    calc ∑ i ∈ S, a i * ((Real.cos (x / 2) : ℂ) ^ (v + α i) * (Real.sin (x / 2) : ℂ) ^ (w + β i))
        = (∑ i ∈ S, a i * (Real.cos (x / 2) : ℂ) ^ α i * (Real.sin (x / 2) : ℂ) ^ β i) *
            ((Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ w) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [ofReal_cpow_add_natCast hc, ofReal_cpow_add_natCast hs]
          ring
      _ = (∑ j ∈ T, b j * (Real.cos (x / 2) : ℂ) ^ γ j * (Real.sin (x / 2) : ℂ) ^ δ j) *
            ((Real.cos (x / 2) : ℂ) ^ v * (Real.sin (x / 2) : ℂ) ^ w) := by rw [hx']
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [ofReal_cpow_add_natCast hc, ofReal_cpow_add_natCast hs]
          ring

lemma even_sum (N : ℕ) (P Q : ℂ) :
    (P + Q) ^ N + (-P + Q) ^ N =
      2 * ∑ j ∈ range (N / 2 + 1), (N.choose (2 * j) : ℂ) * P ^ (2 * j) * Q ^ (N - 2 * j) := by
  rw [add_pow, add_pow, ← sum_add_distrib, range_eq_Icc_zero, range_eq_Icc_zero, mul_sum]
  rw [sum_Icc_eq_sum_even 0 N _ (fun m _ hm ↦ by rw [neg_pow, hm.neg_one_pow]; ring)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow, (even_two_mul j).neg_one_pow]
  ring

lemma odd_sum (N : ℕ) (P Q : ℂ) :
    (P + Q) ^ N - (-P + Q) ^ N =
      2 * ∑ j ∈ Icc 1 ((N + 1) / 2),
        (N.choose (2 * j - 1) : ℂ) * P ^ (2 * j - 1) * Q ^ (N - (2 * j - 1)) := by
  rw [add_pow, add_pow, ← sum_sub_distrib, range_eq_Icc_zero, mul_sum]
  rw [sum_Icc_eq_sum_odd 0 N _ (fun m _ hm ↦ by rw [neg_pow, hm.neg_one_pow]; ring)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_Icc] at hj
  rw [neg_pow, (show Odd (2 * j - 1) from ⟨j - 1, by omega⟩).neg_one_pow]
  ring

lemma even_part_pt (n : ℕ) (X Y : ℂ) (h : X ^ 2 + Y ^ 2 = 1) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) * X ^ (2 * k) * Y ^ (2 * n - 2 * k) =
      ∑ j ∈ range (n / 2 + 1), ((n.choose (2 * j) : ℂ) * 4 ^ j) * X ^ (2 * j) * Y ^ (2 * j) := by
  have A := even_sum (2 * n) X Y
  have B := even_sum n (2 * X * Y) 1
  rw [show 2 * n / 2 = n by omega] at A
  have h1 : (X + Y) ^ (2 * n) = (2 * X * Y + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  have h2 : (-X + Y) ^ (2 * n) = (-(2 * X * Y) + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  rw [h1, h2, B] at A
  have e : ∀ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℂ) * (2 * X * Y) ^ (2 * j) *
      1 ^ (n - 2 * j) = (n.choose (2 * j) : ℂ) * 4 ^ j * X ^ (2 * j) * Y ^ (2 * j) :=
    fun j _ ↦ by rw [one_pow, mul_pow, mul_pow, pow_mul 2 2 j]; norm_num; ring
  rw [sum_congr rfl e] at A
  linear_combination -A / 2

lemma odd_part_pt (n : ℕ) (X Y : ℂ) (h : X ^ 2 + Y ^ 2 = 1) :
    ∑ k ∈ Icc 1 n, ((2 * n).choose (2 * k - 1) : ℂ) * X ^ (2 * k - 1) *
        Y ^ (2 * n - (2 * k - 1)) =
      ∑ j ∈ Icc 1 ((n + 1) / 2), ((n.choose (2 * j - 1) : ℂ) * 2 ^ (2 * j - 1)) *
        X ^ (2 * j - 1) * Y ^ (2 * j - 1) := by
  have A := odd_sum (2 * n) X Y
  have B := odd_sum n (2 * X * Y) 1
  rw [show (2 * n + 1) / 2 = n by omega] at A
  have h1 : (X + Y) ^ (2 * n) = (2 * X * Y + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  have h2 : (-X + Y) ^ (2 * n) = (-(2 * X * Y) + 1) ^ n := by
    rw [pow_mul]; congr 1; linear_combination h
  rw [h1, h2, B] at A
  have e : ∀ j ∈ Icc 1 ((n + 1) / 2), (n.choose (2 * j - 1) : ℂ) * (2 * X * Y) ^ (2 * j - 1) *
      1 ^ (n - (2 * j - 1)) =
      (n.choose (2 * j - 1) : ℂ) * 2 ^ (2 * j - 1) * X ^ (2 * j - 1) * Y ^ (2 * j - 1) :=
    fun j _ ↦ by rw [one_pow, mul_pow, mul_pow]; ring
  rw [sum_congr rfl e] at A
  linear_combination -A / 2

lemma hJ_evenL (n k : ℕ) (hk : k ≤ n) (v : ℂ) :
    hJ (v + ((2 * k : ℕ) : ℂ)) (0 + ((2 * n - 2 * k : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (2 * n) * (((2 * (n - k)).choose (n - k) : ℂ) *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹) := by
  unfold hJ
  have e1 : ((2 * n - 2 * k : ℕ) : ℂ) = 2 * ((n - k : ℕ) : ℂ) := by
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega]; push_cast; ring
  have e2 : ((n - k : ℕ) : ℂ) = (n : ℂ) - k := Nat.cast_sub hk
  rw [e1, zero_add, gB_central_nat,
    show -(v + ((2 * k : ℕ) : ℂ)) - 2 * ((n - k : ℕ) : ℂ) = -v - ((2 * n : ℕ) : ℂ) by
      rw [e2]; push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + ((2 * k : ℕ) : ℂ) + 2 * ((n - k : ℕ) : ℂ)) / 2),
    show (v + ((2 * k : ℕ) : ℂ) + 2 * ((n - k : ℕ) : ℂ)) / 2 = (2 * n + v) / 2 by
      rw [e2]; push_cast; ring,
    show (2 * (n : ℂ) + v) / 2 - (v + ((2 * k : ℕ) : ℂ)) / 2 = n - k by push_cast; ring,
    show v + ((2 * k : ℕ) : ℂ) = 2 * k + v by push_cast; ring]
  ring

lemma hJ_evenR (j : ℕ) (v : ℂ) :
    hJ (v + ((2 * j : ℕ) : ℂ)) (0 + ((2 * j : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (4 * j) * (((2 * j).choose j : ℂ) *
        gammaBinom (2 * j + v) ((2 * j + v) / 2) * (gammaBinom ((4 * j + v) / 2) j)⁻¹) := by
  unfold hJ
  rw [zero_add, show ((2 * j : ℕ) : ℂ) = 2 * (j : ℂ) by push_cast; ring, gB_central_nat,
    show -(v + 2 * (j : ℂ)) - 2 * j = -v - ((4 * j : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + 2 * (j : ℂ) + 2 * j) / 2),
    show (v + 2 * (j : ℂ) + 2 * j) / 2 = (4 * j + v) / 2 by ring,
    show (4 * (j : ℂ) + v) / 2 - (v + 2 * j) / 2 = j by ring,
    show v + 2 * (j : ℂ) = 2 * j + v by ring]
  ring

lemma hJ_oddL (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (v : ℂ) :
    hJ (v + ((2 * k - 1 : ℕ) : ℂ)) (1 + ((2 * n - (2 * k - 1) : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (2 * n + 1) * (((2 * (n - k + 1)).choose (n - k + 1) : ℂ) *
        gammaBinom (2 * k - 1 + v) ((2 * k - 1 + v) / 2) *
        (gammaBinom ((2 * n + v + 1) / 2) ((n : ℂ) - k + 1))⁻¹) := by
  unfold hJ
  have e0 : ((2 * k - 1 : ℕ) : ℂ) = 2 * (k : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e1 : 1 + ((2 * n - (2 * k - 1) : ℕ) : ℂ) = 2 * ((n - k + 1 : ℕ) : ℂ) := by
    rw [show 2 * n - (2 * k - 1) = 2 * (n - k + 1) - 1 by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have e2 : ((n - k + 1 : ℕ) : ℂ) = (n : ℂ) - k + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hk]; push_cast; ring
  rw [e1, gB_central_nat, e0,
    show -(v + (2 * (k : ℂ) - 1)) - 2 * ((n - k + 1 : ℕ) : ℂ) = -v - ((2 * n + 1 : ℕ) : ℂ) by
      rw [e2]; push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + (2 * (k : ℂ) - 1) + 2 * ((n - k + 1 : ℕ) : ℂ)) / 2),
    show (v + (2 * (k : ℂ) - 1) + 2 * ((n - k + 1 : ℕ) : ℂ)) / 2 = (2 * n + v + 1) / 2 by
      rw [e2]; ring,
    show (2 * (n : ℂ) + v + 1) / 2 - (v + (2 * k - 1)) / 2 = n - k + 1 by ring,
    show v + (2 * (k : ℂ) - 1) = 2 * k - 1 + v by ring]
  ring

lemma hJ_oddR (j : ℕ) (hj : 1 ≤ j) (v : ℂ) :
    hJ (v + ((2 * j - 1 : ℕ) : ℂ)) (1 + ((2 * j - 1 : ℕ) : ℂ)) =
      2 ^ (-v) * Real.pi / 2 ^ (4 * j - 1) * (((2 * j).choose j : ℂ) *
        gammaBinom (2 * j - 1 + v) ((2 * j - 1 + v) / 2) *
        (gammaBinom ((4 * j + v - 1) / 2) j)⁻¹) := by
  unfold hJ
  have e0 : ((2 * j - 1 : ℕ) : ℂ) = 2 * (j : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e0, show 1 + (2 * (j : ℂ) - 1) = 2 * j by ring, gB_central_nat,
    show -(v + (2 * (j : ℂ) - 1)) - 2 * j = -v - ((4 * j - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    two_cpow_sub_natCast, gammaBinom_symm ((v + (2 * (j : ℂ) - 1) + 2 * j) / 2),
    show (v + (2 * (j : ℂ) - 1) + 2 * j) / 2 = (4 * j + v - 1) / 2 by ring,
    show (4 * (j : ℂ) + v - 1) / 2 - (v + (2 * j - 1)) / 2 = j by ring,
    show v + (2 * (j : ℂ) - 1) = 2 * j - 1 + v by ring]
  ring

/-- `∑_k C(m-k, k) q^k`, the Fibonacci-type polynomial behind Waring's formula. -/
noncomputable def wG (q : ℂ) (m : ℕ) : ℂ := ∑ k ∈ range (m + 1), ((m - k).choose k : ℂ) * q ^ k

lemma choose_zero_succ' (k : ℕ) : ((0 : ℕ).choose (k + 1) : ℂ) = 0 := by simp

lemma wG_rec (q : ℂ) (m : ℕ) : wG q (m + 2) = wG q (m + 1) + q * wG q m := by
  have h2 : ∀ k, ((m + 1 - k).choose (k + 1) : ℂ) =
      ((m - k).choose (k + 1) : ℂ) + ((m - k).choose k : ℂ) := by
    intro k
    by_cases hk : k ≤ m
    · rw [show m + 1 - k = (m - k) + 1 by omega, Nat.choose_succ_succ']; push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show m + 1 - (j + 1) = 0 by omega, show m - (j + 1) = 0 by omega]
      simp
  have h1 : wG q (m + 2) =
      1 + ∑ k ∈ range (m + 2), ((m + 1 - k).choose (k + 1) : ℂ) * q ^ (k + 1) := by
    unfold wG
    rw [sum_range_succ', add_comm]
    congr 1
    · simp
    · exact sum_congr rfl fun k _ ↦ by rw [show m + 2 - (k + 1) = m + 1 - k by omega]
  have h3 : wG q (m + 1) =
      1 + ∑ k ∈ range (m + 1), ((m - k).choose (k + 1) : ℂ) * q ^ (k + 1) := by
    unfold wG
    rw [sum_range_succ', add_comm]
    congr 1
    · simp
    · exact sum_congr rfl fun k _ ↦ by rw [show m + 1 - (k + 1) = m - k by omega]
  have h4 : ∑ k ∈ range (m + 2), ((m - k).choose (k + 1) : ℂ) * q ^ (k + 1) =
      ∑ k ∈ range (m + 1), ((m - k).choose (k + 1) : ℂ) * q ^ (k + 1) := by
    rw [sum_range_succ, show m - (m + 1) = 0 by omega, choose_zero_succ', zero_mul, add_zero]
  have h5 : ∑ k ∈ range (m + 2), ((m - k).choose k : ℂ) * q ^ (k + 1) = q * wG q m := by
    unfold wG
    rw [sum_range_succ, show m - (m + 1) = 0 by omega, choose_zero_succ', zero_mul, add_zero,
      mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h1, sum_congr rfl fun k _ ↦ by rw [h2 k], h3]
  simp only [add_mul, sum_add_distrib]
  rw [h4, h5]
  ring

lemma wG_eq (X Y : ℂ) (h : X + Y = 1) (m : ℕ) :
    wG (-(X * Y)) m = ∑ i ∈ range (m + 1), X ^ i * Y ^ (m - i) := by
  set H : ℕ → ℂ := fun m ↦ ∑ i ∈ range (m + 1), X ^ i * Y ^ (m - i) with hHdef
  have hH : ∀ m, H (m + 1) = X ^ (m + 1) + Y * H m := by
    intro m
    simp only [hHdef]
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
    ring
  have hH2 : ∀ m, H (m + 2) = H (m + 1) + -(X * Y) * H m := by
    intro m
    rw [hH (m + 1), hH m]
    linear_combination (X ^ (m + 1) + Y * H m) * h
  suffices ∀ m, wG (-(X * Y)) m = H m ∧ wG (-(X * Y)) (m + 1) = H (m + 1) from (this m).1
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [wG, hHdef], ?_⟩
    simp only [wG, hHdef]
    simp [sum_range_succ]
    linear_combination -h
  | succ m ih => exact ⟨ih.2, by rw [wG_rec, hH2, ih.1, ih.2]⟩

lemma lucas_eq (X Y : ℂ) (h : X + Y = 1) (m : ℕ) :
    X ^ (m + 1) + Y ^ (m + 1) = 2 * wG (-(X * Y)) (m + 1) - wG (-(X * Y)) m := by
  rw [wG_eq X Y h, wG_eq X Y h]
  have e1 : ∑ i ∈ range (m + 1 + 1), X ^ i * Y ^ (m + 1 - i) =
      X ^ (m + 1) + Y * ∑ i ∈ range (m + 1), X ^ i * Y ^ (m - i) := by
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
    ring
  have e2 : ∑ i ∈ range (m + 1 + 1), X ^ i * Y ^ (m + 1 - i) =
      Y ^ (m + 1) + X * ∑ i ∈ range (m + 1), X ^ i * Y ^ (m - i) := by
    rw [sum_range_succ', mul_sum, add_comm]
    simp only [Nat.sub_zero, pow_zero, one_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show m + 1 - (i + 1) = m - i by omega, pow_succ]
    ring
  linear_combination -e1 - e2 - (∑ i ∈ range (m + 1), X ^ i * Y ^ (m - i)) * h

lemma waring_coeff (m k : ℕ) (hk : k ≤ m) :
    ((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) - k) * ((m + 1 - k).choose k : ℂ) =
      2 * ((m + 1 - k).choose k : ℂ) - ((m - k).choose k : ℂ) := by
  have hne : ((m + 1 : ℕ) : ℂ) - k ≠ 0 := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast (by omega : m + 1 - k ≠ 0)
  have e := Nat.choose_mul_succ_eq (m - k) k
  rw [show m - k + 1 = m + 1 - k by omega] at e
  rw [div_mul_eq_mul_div, div_eq_iff hne]
  by_cases hk2 : k ≤ m + 1 - k
  · have e' : ((m - k).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) =
        ((m + 1 - k).choose k : ℂ) * ((m + 1 - k - k : ℕ) : ℂ) := by exact_mod_cast e
    rw [Nat.cast_sub hk2, Nat.cast_sub (by omega)] at e'
    push_cast at e' ⊢
    linear_combination e'
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - k < k),
      Nat.choose_eq_zero_of_lt (by omega : m - k < k)]
    simp

lemma waring_pt (m : ℕ) (X Y : ℂ) (h : X + Y = 1) :
    X ^ (m + 1) + Y ^ (m + 1) = ∑ k ∈ range ((m + 1) / 2 + 1),
      ((-1) ^ k * ((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) - k) * ((m + 1 - k).choose k : ℂ)) *
        (X * Y) ^ k := by
  rw [lucas_eq X Y h]
  unfold wG
  have hz : ∀ (a : ℕ), ∀ k ∈ range (a + 1), k ∉ range ((m + 1) / 2 + 1) → a ≤ m + 1 →
      ((a - k).choose k : ℂ) * (-(X * Y)) ^ k = 0 := by
    intro a k _ hk ha
    rw [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : a - k < k)]
    simp
  rw [← sum_subset (fun k hk ↦ by rw [mem_range] at hk ⊢; omega)
      (fun k hk hk' ↦ hz (m + 1) k hk hk' le_rfl),
    ← sum_subset (fun k hk ↦ by rw [mem_range] at hk ⊢; omega)
      (fun k hk hk' ↦ hz m k hk hk' (by omega)),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have hc := waring_coeff m k (by omega)
  rw [neg_eq_neg_one_mul (X * Y), mul_pow]
  linear_combination (-((-1) ^ k * (X * Y) ^ k)) * hc

lemma hJ_war_L (N : ℕ) (v : ℂ) :
    hJ (v + ((2 * N : ℕ) : ℂ)) v = 2 ^ (-2 * v) * Real.pi / 2 ^ (2 * N) *
      (gammaBinom (2 * N + v) ((2 * N + v) / 2) * gammaBinom v (v / 2) *
        (gammaBinom (N + v) (v / 2))⁻¹) := by
  unfold hJ
  rw [show v + ((2 * N : ℕ) : ℂ) = 2 * N + v by push_cast; ring,
    show -(2 * (N : ℂ) + v) - v = -2 * v - ((2 * N : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast, gB_symm_half, show (2 * (N : ℂ) + v + v) / 2 = N + v by ring]
  ring

lemma hJ_war_R (k : ℕ) {v : ℂ} (hv : -1 < v.re) :
    hJ (v + ((2 * k : ℕ) : ℂ)) (v + ((2 * k : ℕ) : ℂ)) = 2 ^ (-2 * v) * Real.pi / 2 ^ (4 * k) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) := by
  have hr : -1 < (2 * (k : ℂ) + v).re := by
    have := re_add_two_mul_natCast hv k
    rwa [add_comm] at this
  rw [show v + ((2 * k : ℕ) : ℂ) = 2 * k + v by push_cast; ring, hJ_self hr,
    show -2 * (2 * (k : ℂ) + v) = -2 * v - ((4 * k : ℕ) : ℂ) by push_cast; ring,
    two_cpow_sub_natCast]
  ring

@[expose] public section

open Finset

/-- **The generalized binomial coefficient at natural arguments.** For all natural numbers $n$
and $k$, the generalized binomial coefficient of complex arguments at $(n, k)$, namely
$\Gamma(n+1)/(\Gamma(k+1)\,\Gamma(n-k+1))$, equals the ordinary binomial coefficient
$\binom{n}{k}$; in particular it is $0$ when $k > n$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2 (definitions of the binomial and the
generalized binomial coefficients). -/
private theorem gammaBinom_natCast (n k : ℕ) : gammaBinom n k = n.choose k := by
  unfold gammaBinom
  rcases le_or_gt k n with h | h
  · have e : (n : ℂ) - k + 1 = ((n - k : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub h]
    rw [e, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ h]
  · obtain ⟨d, rfl⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
    have e : (n : ℂ) - ((n + d + 1 : ℕ) : ℂ) + 1 = -(d : ℂ) := by
      push_cast; ring
    rw [e, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- **The generalized binomial coefficient with lower argument zero.** For every complex number $u$
with $\operatorname{Re} u > -1$, the generalized binomial coefficient of complex arguments
$\binom{u}{0} = \Gamma(u+1)/(\Gamma(1)\,\Gamma(u+1))$ equals $1$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2, equation (7). -/
public theorem gammaBinom_zero_right (u : ℂ) (hu : -1 < u.re) : gammaBinom u 0 = 1 := by
  have h : Complex.Gamma (u + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [gammaBinom, Complex.Gamma_one, h]

/-! ## Lemma 1: the integrals -/

/-- **Integral of a complex power of $\cos(x/2)$ over $[0, \pi]$.** For every complex number $u$
with $\operatorname{Re} u > -1$,
$$
\int_0^\pi \cos(x/2)^u \, dx = 2^{-u} \pi \binom{u}{u/2},
$$
where $\cos(x/2)^u$ is the principal complex power of the nonnegative real $\cos(x/2)$ and
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial coefficient
of complex arguments.

This is the first equality of equation (8) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
private theorem integral_cos_half_cpow (u : ℂ) (hu : -1 < u.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos (x / 2) : ℂ)) ^ u =
      (2 : ℂ) ^ (-u) * Real.pi * gammaBinom u (u / 2) := by
  have h := integral_cos_half_cpow_mul_sin_half_cpow u 0 hu (by simp)
  simp only [Complex.cpow_zero, mul_one, sub_zero, add_zero, zero_div] at h
  rw [h, gammaBinom_zero_right 0 (by simp),
    gammaBinom_self (by rw [Complex.div_ofNat_re]; linarith)]
  simp

/-- **Integral of $\sin(x/2)$ to a complex power over $[0, \pi]$.** For every complex number $u$
with $\operatorname{Re} u > -1$,
$$
\int_0^\pi \sin(x/2)^u \, dx = 2^{-u} \pi \binom{u}{u/2},
$$
where $\sin(x/2)^u$ is the principal complex power of the nonnegative real $\sin(x/2)$ and
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial coefficient
of complex arguments.

This is the second equality of equation (8) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
private theorem integral_sin_half_cpow (u : ℂ) (hu : -1 < u.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.sin (x / 2) : ℂ)) ^ u =
      (2 : ℂ) ^ (-u) * Real.pi * gammaBinom u (u / 2) := by
  have h := integral_cos_half_cpow_mul_sin_half_cpow 0 u (by simp) hu
  simp only [Complex.cpow_zero, one_mul, zero_add, zero_div] at h
  rw [h, gammaBinom_zero_right 0 (by simp),
    gammaBinom_zero_right _ (by rw [Complex.div_ofNat_re]; linarith)]
  simp

/-- **Integral of $\cos^m x \, \sin^v x$ over $[0, \pi]$.** For every natural number $m$ and every
complex number $v$ with $\operatorname{Re} v > -1$, the integral
$\int_0^\pi \cos^m x \, \sin(x)^v \, dx$ equals
$2^{-m-v} \pi \binom{m}{m/2} \binom{v}{v/2} \binom{(m+v)/2}{m/2}^{-1}$ if $m$ is even and $0$
if $m$ is odd. Here $\sin(x)^v$ is the principal complex power of the nonnegative real $\sin x$
and $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments.

This is equation (11) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
private theorem integral_cos_pow_mul_sin_cpow (m : ℕ) (v : ℂ) (hv : -1 < v.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos x : ℂ)) ^ m * ((Real.sin x : ℂ)) ^ v =
      if Even m then
        (2 : ℂ) ^ (-(m : ℂ) - v) * Real.pi * gammaBinom m ((m : ℂ) / 2) *
          gammaBinom v (v / 2) * (gammaBinom ((m + v) / 2) ((m : ℂ) / 2))⁻¹
      else 0 := by
  rw [(ko_K m v hv).2]
  rfl

/-! ## Knuth's old sum and its generalizations -/

/-- **Two-parameter generalization of Knuth's old sum.** For all natural numbers $m$ and $n$ and
every real number $v > -1$,
$$
\sum_{k=0}^{n} \frac{(-1)^k \binom{n}{k}}{2^{k+m}} \binom{2k+2m+v}{(2k+2m+v)/2}
\binom{k+m+v}{v/2}^{-1}
$$
equals, if $n$ is even,
$$
\sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m}{2k}}{2^{n+2k}} \binom{2k+n}{(2k+n)/2}
\binom{(2k+n+v)/2}{(2k+n)/2}^{-1}
$$
and, if $n$ is odd,
$$
-\sum_{k=1}^{\lfloor (m+1)/2 \rfloor} \frac{\binom{m}{2k-1}}{2^{n+2k-1}}
\binom{2k+n-1}{(2k+n-1)/2} \binom{(2k+n-1+v)/2}{(2k+n-1)/2}^{-1}.
$$
Here $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments, which at natural arguments is the ordinary binomial coefficient.

This is equation (14) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 2 (`integers-2026-A19-thm-2`). -/
private theorem knuth_old_sum_gammaBinom_shift (m n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ (k + m) *
          gammaBinom (2 * k + 2 * m + v) ((2 * k + 2 * m + v) / 2) *
          (gammaBinom (k + m + v) (v / 2))⁻¹ =
      if Even n then
        ∑ k ∈ range (m / 2 + 1),
          (m.choose (2 * k) : ℂ) / 2 ^ (n + 2 * k) *
            gammaBinom (2 * k + n) ((2 * k + n) / 2) *
            (gammaBinom ((2 * k + n + v) / 2) ((2 * k + n) / 2))⁻¹
      else
        -∑ k ∈ Icc 1 ((m + 1) / 2),
          (m.choose (2 * k - 1) : ℂ) / 2 ^ (n + 2 * k - 1) *
            gammaBinom (2 * k + n - 1) ((2 * k + n - 1) / 2) *
            (gammaBinom ((2 * k + n - 1 + v) / 2) ((2 * k + n - 1) / 2))⁻¹ := by
  have hv' := re_ofReal_gt hv
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ (k + m) =
      ∑ k ∈ Icc 0 m, (m.choose k : ℂ) * (-1) ^ n * t ^ (n + k) := by
    intro t
    rw [← range_eq_Icc_zero, ← range_eq_Icc_zero]
    have h1 := sum_neg_one_pow_choose_one_add_pow n t
    have h2 := add_pow t 1 m
    simp only [one_pow, mul_one] at h2
    calc ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ (k + m)
        = (∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ k) * (t + 1) ^ m := by
          rw [sum_mul]; exact sum_congr rfl fun k _ ↦ by rw [pow_add, add_comm t]; ring
      _ = _ := by
          rw [h1, h2, mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  have key := master_cos 0 n 0 m _ _ (fun k ↦ k + m) (fun k ↦ n + k) hP v hv'
  simp_rw [L_eq, K_eq] at key
  rw [← mul_right_inj' (c_ne_zero hv'), range_eq_Icc_zero, mul_sum]
  rw [show (∑ k ∈ Icc 0 n, (2 ^ (-(v : ℂ)) * Real.pi * gammaBinom v (v / 2)) *
      ((-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ (k + m) *
        gammaBinom (2 * k + 2 * m + v) ((2 * k + 2 * m + v) / 2) *
        (gammaBinom (k + m + v) (v / 2))⁻¹)) =
      ∑ k ∈ Icc 0 n, (-1) ^ k * (n.choose k : ℂ) *
        ((2 ^ (-(v : ℂ)) * Real.pi * gammaBinom v (v / 2)) *
          (1 / 2 ^ (k + m) * gammaBinom (2 * ((k + m : ℕ) : ℂ) + v)
            ((2 * ((k + m : ℕ) : ℂ) + v) / 2) * (gammaBinom ((k + m : ℕ) + v) (v / 2))⁻¹)) from
    sum_congr rfl fun k _ ↦ by push_cast; ring_nf, key]
  split_ifs with hn
  · rw [sum_Icc_eq_sum_even 0 m _ (fun k _ hk ↦ by
      rw [ite_eq_right (fun h ↦ by
        exact (Nat.not_even_iff_odd.mpr hk) ((Nat.even_add.mp h).mp hn)), mul_zero]),
      mul_sum, show (0 + 1) / 2 = 0 by rfl, ← range_eq_Icc_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left (hn.add (even_two_mul k)), hn.neg_one_pow,
      gB_symm_half (2 * (k : ℂ) + n) (v : ℂ)]
    push_cast
    ring_nf
  · have hn' := Nat.not_even_iff_odd.mp hn
    rw [sum_Icc_eq_sum_odd 0 m _ (fun k _ hk ↦ by
      rw [ite_eq_right (fun h ↦ by
        exact hn ((Nat.even_add.mp h).mpr hk)), mul_zero]),
      mul_neg, mul_sum, show (0 + 2) / 2 = 1 by rfl, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have hev : Even (n + (2 * k - 1)) := by
      obtain ⟨j, hj⟩ := hn'; exact ⟨j + k, by omega⟩
    have e : ((n + (2 * k - 1) : ℕ) : ℂ) = 2 * k + n - 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [ite_eq_left hev, hn'.neg_one_pow,
      show n + 2 * k - 1 = n + (2 * k - 1) by omega, e,
      gB_symm_half (2 * (k : ℂ) + n - 1) (v : ℂ)]
    ring_nf

/-- **One-parameter generalization of Knuth's old sum.** For every natural number $n$ and every
real number $v > -1$,
$$
\sum_{k=0}^{n} \frac{(-1)^k \binom{n}{k}}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
$$
equals $\binom{n}{n/2} 2^{-n} \binom{(n+v)/2}{v/2}^{-1}$ if $n$ is even and $0$ if $n$ is odd.
Here $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex arguments, which at natural arguments is the ordinary binomial coefficient.

This is equation (15) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 1 (`integers-2026-A19-cor-1`). -/
private theorem knuth_old_sum_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ k *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      if Even n then
        (n.choose (n / 2) : ℂ) / 2 ^ n * (gammaBinom ((n + v) / 2) (v / 2))⁻¹
      else 0 := by
  have h := knuth_old_sum_gammaBinom_shift 0 n v hv
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.zero_div, zero_add] at h
  rw [h]
  split_ifs with hn
  · rw [sum_range_one]
    simp only [Nat.choose_self, Nat.cast_one, mul_zero, add_zero, zero_add, CharP.cast_eq_zero]
    rw [gB_natCast_half_of_even hn, gB_symm_half (n : ℂ) (v : ℂ)]
    ring
  · simp

/-- **Even-index binomial sum with inverse generalized binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}
= \frac{1}{2^n} \binom{2n+v}{(2n+v)/2} \binom{n+v}{v/2}^{-1}.
$$

This is equation (16) of the source, the case $n = 0$ of its two-parameter identity (14), whose
parameter $m$ is called $n$ here.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 2 (`integers-2026-A19-cor-2`). -/
private theorem sum_choose_two_mul_inv_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ =
      1 / 2 ^ n * gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹ := by
  have h := knuth_old_sum_gammaBinom_shift n 0 v hv
  rw [ite_eq_left (by decide : Even 0)] at h
  simp only [zero_add, sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    CharP.cast_eq_zero, mul_zero, add_zero] at h
  rw [one_mul] at h
  rw [h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_central_nat, show 2 * (k : ℂ) / 2 = k by ring]

/-- **Odd-index binomial sum with inverse generalized binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=1}^{\lceil n/2 \rceil} \binom{n}{2k-1} \frac{2^n}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}
= \frac{1}{2} \binom{2n+v+2}{(2n+v+2)/2} \binom{n+v+1}{v/2}^{-1} -
\binom{2n+v}{(2n+v)/2} \binom{n+v}{v/2}^{-1}.
$$

This is equation (17) of the source, the case $n = 1$ of its two-parameter identity (14), whose
parameter $m$ is called $n$ here.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 2 (`integers-2026-A19-cor-2`). -/
private theorem sum_choose_two_mul_sub_one_inv_gammaBinom (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℂ) * 2 ^ n / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ =
      1 / 2 * gammaBinom (2 * n + v + 2) ((2 * n + v + 2) / 2) *
          (gammaBinom (n + v + 1) (v / 2))⁻¹ -
        gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹ := by
  have h := knuth_old_sum_gammaBinom_shift n 1 v hv
  rw [ite_eq_right (by decide : ¬ Even 1)] at h
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, CharP.cast_eq_zero, mul_zero] at h
  have hS : ∑ k ∈ Icc 1 ((n + 1) / 2),
      (n.choose (2 * k - 1) : ℂ) * 2 ^ n / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
        (gammaBinom ((2 * k + v) / 2) k)⁻¹ =
      2 ^ n * ∑ k ∈ Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℂ) / 2 ^ (1 + 2 * k - 1) *
          gammaBinom (2 * k + 1 - 1) ((2 * k + 1 - 1) / 2) *
          (gammaBinom ((2 * k + 1 - 1 + v) / 2) ((2 * k + 1 - 1) / 2))⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show 1 + 2 * k - 1 = 2 * k by omega, add_sub_cancel_right, gB_central_nat,
      show 2 * (k : ℂ) / 2 = k by ring]
    ring
  rw [hS, ← neg_neg (∑ k ∈ Icc 1 ((n + 1) / 2), _), ← h]
  field_simp
  ring_nf

private lemma t9_aux (m n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1) =
      if Even n then ∑ k ∈ range (m / 2 + 1), (m.choose (2 * k) : ℚ) / (2 * k + n + 1)
      else -∑ k ∈ Icc 1 ((m + 1) / 2), (m.choose (2 * k - 1) : ℚ) / (2 * k + n) := by
  have h := knuth_old_sum_gammaBinom_shift m n 1 (by norm_num)
  simp only [Complex.ofReal_one] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [show (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * 2 ^ (k + m) /
      ((k : ℂ) + m + 1)) = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ (k + m) *
        gammaBinom (2 * k + 2 * m + 1) ((2 * k + 2 * m + 1) / 2) *
        (gammaBinom (k + m + 1) (1 / 2))⁻¹ from sum_congr rfl fun k _ ↦ by
    rw [show 2 * (k : ℂ) + 2 * m + 1 = 2 * ((k + m : ℕ) : ℂ) + 1 by push_cast; ring,
      show (k : ℂ) + m + 1 = ((k + m : ℕ) : ℂ) + 1 by push_cast; ring, mul_assoc _ (gammaBinom _ _),
      gB_E, show (4 : ℂ) ^ (k + m) = 2 ^ (k + m) * 2 ^ (k + m) by rw [← mul_pow]; norm_num]
    have : ((k + m : ℕ) : ℂ) + 1 ≠ 0 := by norm_cast
    field_simp, h]
  split_ifs with hn
  · push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    obtain ⟨j, rfl⟩ := hn
    rw [show 2 * (k : ℂ) + ((j + j : ℕ) : ℂ) = 2 * ((k + j : ℕ) : ℂ) by push_cast; ring,
      mul_assoc _ (gammaBinom _ _), gB_F (k + j), show j + j + 2 * k = 2 * (k + j) by ring, pow_mul,
      show (4 : ℂ) ^ (k + j) = (2 ^ 2) ^ (k + j) by norm_num]
    have : 2 * ((k + j : ℕ) : ℂ) + 1 ≠ 0 := by norm_cast
    field_simp
  · push_cast
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hn
    rw [show 2 * (k : ℂ) + ((2 * j + 1 : ℕ) : ℂ) - 1 = 2 * ((k + j : ℕ) : ℂ) by push_cast; ring,
      mul_assoc _ (gammaBinom _ _), gB_F (k + j), show 2 * j + 1 + 2 * k - 1 = 2 * (k + j) by omega,
      pow_mul, show (4 : ℂ) ^ (k + j) = (2 ^ 2) ^ (k + j) by norm_num]
    have : 2 * ((k + j : ℕ) : ℂ) + 1 ≠ 0 := by norm_cast
    have h' : 2 * (k : ℂ) + 2 * j + 1 ≠ 0 := by norm_cast
    push_cast at this ⊢
    field_simp
    have e : (1 + (k : ℂ) * 2 + j * 2)⁻¹ * (1 + k * 2 + j * 2) = 1 :=
      inv_mul_cancel₀ (by norm_cast; omega)
    linear_combination (-(m.choose (2 * k - 1) : ℂ)) * e

/-- **Odd-index binomial sum with odd reciprocal weights.** For every natural number $n$,
$$\sum_{k=1}^{\lceil n/2 \rceil} \frac{1}{2k+1} \binom{n}{2k-1} =
\frac{2^{n+1}}{n+2} - \frac{2^n}{n+1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 1 (`integers-2026-A19-prop-1`). -/
private theorem sum_choose_odd_div_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Icc 1 ((n + 1) / 2), (n.choose (2 * k - 1) : ℚ) / (2 * k + 1) =
      2 ^ (n + 1) / (n + 2) - 2 ^ n / (n + 1) := by
  have h := t9_aux n 1
  have h1 : ¬ Even 1 := by decide
  simp only [h1, ite_false, sum_range_succ, sum_range_zero, Nat.choose_one_right,
    Nat.choose_zero_right, pow_zero, pow_one, Nat.cast_one, Nat.cast_zero, zero_add] at h
  linear_combination h

/-- **Alternating binomial sum of $2^{k+m}/(k+m+1)$.** For all natural numbers $m$ and $n$, the
rational number $S = \sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^{k+m}}{k+m+1}$ satisfies
$$S = \sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m}{2k}}{2k+n+1}$$
when $n$ is even, and
$$S = -\sum_{k=1}^{\lfloor (m+1)/2 \rfloor} \frac{\binom{m}{2k-1}}{2k+n}$$
when $n$ is odd.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 2 (`integers-2026-A19-prop-2`). -/
private theorem sum_neg_one_pow_choose_two_pow_div_add_one (m n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1) =
      if Even n then ∑ k ∈ range (m / 2 + 1), (m.choose (2 * k) : ℚ) / (2 * k + n + 1)
      else -∑ k ∈ Icc 1 ((m + 1) / 2), (m.choose (2 * k - 1) : ℚ) / (2 * k + n) := by
  exact t9_aux m n

/-! ## Complements of Knuth's old sum -/

/-- **Alternating convolution of generalized central binomial coefficients.** For every
natural number $n$ and every real $v > -1$, the sum

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{2n-2k+v}{(2n-2k+v)/2}
\binom{n+v}{(2k+v)/2}^{-1}
$$

equals $2^n \binom{n}{n/2} \binom{v}{v/2} \binom{(n+v)/2}{v/2}^{-1}$ when $n$ is even and $0$
when $n$ is odd. Here $\binom{n}{k}$ and $\binom{n}{n/2}$ are ordinary binomial coefficients and
otherwise $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 5 (`integers-2026-A19-thm-5`). -/
private theorem sum_neg_one_pow_choose_gammaBinom_complement (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ =
      if Even n then
        2 ^ n * (n.choose (n / 2) : ℂ) * gammaBinom v (v / 2) *
          (gammaBinom ((n + v) / 2) (v / 2))⁻¹
      else 0 := by
  have hv' := re_ofReal_gt hv
  have key := conv_int n (v : ℂ) (-1) hv'
  have h2v : (2 : ℂ) ^ (-(v : ℂ)) * 2 ^ (v : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
  have eI : ∫ x in (0 : ℝ)..Real.pi,
      (-1 * (Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2) ^ n *
        ((Real.cos (x / 2) : ℂ) ^ (v : ℂ) * (Real.sin (x / 2) : ℂ) ^ (v : ℂ)) =
      (-1) ^ n * 2 ^ (-(v : ℂ)) *
        ∫ x in (0 : ℝ)..Real.pi, (Real.cos x : ℂ) ^ n * (Real.sin x : ℂ) ^ (v : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le Real.pi_pos.le]
    intro x hx
    dsimp only
    rw [sin_cpow_eq_half hx, cos_eq_half x,
      show -1 * (Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2 =
        -1 * ((Real.cos (x / 2) : ℂ) ^ 2 - (Real.sin (x / 2) : ℂ) ^ 2) by ring, mul_pow]
    linear_combination (-(-1) ^ n * ((Real.cos (x / 2) : ℂ) ^ 2 - (Real.sin (x / 2) : ℂ) ^ 2) ^ n *
      ((Real.cos (x / 2) : ℂ) ^ (v : ℂ) * (Real.sin (x / 2) : ℂ) ^ (v : ℂ))) * h2v
  rw [eI, (ko_K n _ hv').2] at key
  simp only [hJ_conv] at key
  have hK : (2 : ℂ) ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero') (pow_ne_zero _ two_ne_zero)
  have e2 : ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) *
      (2 ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) *
      (gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
        (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹)) =
      2 ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) * ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e2] at key
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte] at key ⊢
    apply mul_left_cancel₀ hK
    rw [key, hn.neg_one_pow]
    unfold hJ
    rw [gB_natCast_half_of_even hn, gB_symm_half,
      show -(n : ℂ) - v = -v - n by ring, two_cpow_sub_natCast,
      show -2 * (v : ℂ) = -v + -v by ring, Complex.cpow_add _ _ two_ne_zero]
    have h4 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
    ring
  · simp only [hn, ↓reduceIte, mul_zero] at key ⊢
    exact (mul_eq_zero.mp key).resolve_left hK

/-- **Convolution of generalized central binomial coefficients.** For complex numbers $u$ and
$w$ write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized
binomial coefficient, which is the ordinary binomial coefficient at natural arguments. For
every natural number $n$ and every real number $v > -1$,
$$\sum_{k=0}^{n} \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{2n-2k+v}{(2n-2k+v)/2}
\binom{n+v}{(2k+v)/2}^{-1} = 2^{2n} \binom{v}{v/2}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 6 (`integers-2026-A19-thm-6`). -/
private theorem sum_choose_gammaBinom_convolution (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ =
      2 ^ (2 * n) * gammaBinom v (v / 2) := by
  have hv' := re_ofReal_gt hv
  have key := conv_int n (v : ℂ) 1 hv'
  have e : ∀ x : ℝ, ((Real.cos (x / 2) : ℂ) ^ 2 + (Real.sin (x / 2) : ℂ) ^ 2) ^ n *
      ((Real.cos (x / 2) : ℂ) ^ (v : ℂ) * (Real.sin (x / 2) : ℂ) ^ (v : ℂ)) =
      (Real.cos (x / 2) : ℂ) ^ (v : ℂ) * (Real.sin (x / 2) : ℂ) ^ (v : ℂ) := fun x ↦ by
    rw [cos_half_sq_eq, sub_add_cancel, one_pow, one_mul]
  simp only [one_pow, one_mul, e, integral_eq_hJ hv' hv', hJ_self hv', hJ_conv] at key
  have hK : (2 : ℂ) ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero') (pow_ne_zero _ two_ne_zero)
  have e2 : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (2 ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) *
      (gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
        (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹)) =
      2 ^ (-2 * (v : ℂ)) * Real.pi / 2 ^ (2 * n) * ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e2] at key
  apply mul_left_cancel₀ hK
  rw [key]
  field_simp

/-! ## Identities attached to a polynomial identity
`∑_{k=s}^n f(k) (1+t)^{p(k)} = ∑_{k=m}^r g(k) t^{q(k)}` (equation (28)) -/

/-- **Reciprocal binomial transform of a polynomial identity.** Let $s, n, m, r$ be natural
numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and $p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$. Then
for all complex numbers $u, v$ with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,

$$
\sum_{k=s}^{n} f(k) \binom{p(k)+u+v+1}{u+1}^{-1}
= \frac{u+1}{v+1} \sum_{k=m}^{r} (-1)^{q(k)} g(k) \binom{q(k)+u+v+1}{v+1}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 7 (`integers-2026-A19-thm-7`). -/
private theorem sum_inv_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n, f k * (gammaBinom (p k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) / (v + 1) *
        ∑ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (q k + u + v + 1) (v + 1))⁻¹ := by
  have key := master_half s n m r f g p q hP (2 * v + 1) (2 * u + 1) (re_two_mul_add_one hv)
    (re_two_mul_add_one hu)
  have hv1 : v + 1 ≠ 0 := ne_zero_of_re hv
  have eL : ∀ k ∈ Icc s n, f k * (gammaBinom (p k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) * (f k * hJ (2 * v + 1 + 2 * p k) (2 * u + 1)) := fun k _ ↦ by
    rw [inv_gB_eq_hJ hu hv (p k)]; ring
  have eR : ∀ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (q k + u + v + 1) (v + 1))⁻¹ =
      (v + 1) * ((-1) ^ q k * g k * hJ (2 * v + 1) (2 * u + 1 + 2 * q k)) := fun k _ ↦ by
    rw [show (q k : ℂ) + u + v + 1 = q k + v + u + 1 by ring, inv_gB_eq_hJ hv hu (q k),
      hJ_symm (2 * v + 1)]
    ring
  rw [sum_congr rfl eL, sum_congr rfl eR, ← mul_sum, ← mul_sum, key]
  field_simp

/-- **Shifted central binomial transform of a polynomial identity.** Let $s, n, m, r$ be
natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and $p, q : \mathbb{N} \to \mathbb{N}$
such that $\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every
complex $t$, and let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re}(2(u-p(j))+v) > -1$ for $s \le j \le n$ and
$\operatorname{Re}(2(u-q(j))+v) > -1$ for $m \le j \le r$. Then

$$
\sum_{k=s}^{n} f(k)\, 2^{2p(k)} \binom{2(u-p(k))+v}{(2(u-p(k))+v)/2}
\binom{u-p(k)+v}{v/2}^{-1}
= \binom{v}{v/2}^{-1} \sum_{k=m}^{r} g(k) \binom{2(u-q(k))+v}{(2(u-q(k))+v)/2}
\binom{2q(k)+v}{(2q(k)+v)/2} \binom{u+v}{(2q(k)+v)/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 8 (`integers-2026-A19-thm-8`). -/
private theorem sum_gammaBinom_shift_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc s n,
        f k * 2 ^ (2 * p k) * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          (gammaBinom (u - p k + v) (v / 2))⁻¹ =
      (gammaBinom v (v / 2))⁻¹ *
        ∑ k ∈ Icc m r,
          g k * gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
            gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
            (gammaBinom (u + v) ((2 * q k + v) / 2))⁻¹ := by
  have key := shift_core' s n m r f g p q hP u v hv hp hq
  have hK : (2 : ℂ) ^ (-2 * u - 2 * v) * Real.pi ≠ 0 :=
    mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero'
  have hg := gammaBinom_half_ne_zero hv
  have e1 : ∑ k ∈ Icc s n, f k * hJ (2 * (u - p k) + v) v =
      (2 ^ (-2 * u - 2 * v) * Real.pi) * (gammaBinom v (v / 2) *
        ∑ k ∈ Icc s n, f k * 2 ^ (2 * p k) *
          gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          (gammaBinom (u - p k + v) (v / 2))⁻¹) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hJ_shift_a]
    ring
  have e2 : ∑ k ∈ Icc m r, g k * hJ (2 * (u - q k) + v) (2 * q k + v) =
      (2 ^ (-2 * u - 2 * v) * Real.pi) * ∑ k ∈ Icc m r,
        g k * gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom (u + v) ((2 * q k + v) / 2))⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hJ_shift_b]
    ring
  rw [e1, e2] at key
  have h2 := mul_left_cancel₀ hK key
  rw [h2, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

/-- **Shifted central binomial transform of a polynomial identity, dual form.** Let
$s, n, m, r$ be natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and
$p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$, and
let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re}(2(u-p(j))+v) > -1$ for $s \le j \le n$ and
$\operatorname{Re}(2(u-q(j))+v) > -1$ for $m \le j \le r$. Then

$$
\sum_{k=m}^{r} (-1)^{q(k)} g(k)\, 2^{2q(k)} \binom{2(u-q(k))+v}{(2(u-q(k))+v)/2}
\binom{u-q(k)+v}{v/2}^{-1}
= \binom{v}{v/2}^{-1} \sum_{k=s}^{n} (-1)^{p(k)} f(k) \binom{2(u-p(k))+v}{(2(u-p(k))+v)/2}
\binom{2p(k)+v}{(2p(k)+v)/2} \binom{u+v}{(2p(k)+v)/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 8 (`integers-2026-A19-thm-8`). -/
private theorem sum_gammaBinom_shift_of_binomial_poly_identity' (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc m r,
        (-1) ^ q k * g k * 2 ^ (2 * q k) *
          gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          (gammaBinom (u - q k + v) (v / 2))⁻¹ =
      (gammaBinom v (v / 2))⁻¹ *
        ∑ k ∈ Icc s n,
          (-1) ^ p k * f k * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
            gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
            (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹ := by
  have key := shift_core s n m r f g p q hP u v hv hp hq
  have hK : (2 : ℂ) ^ (-2 * u - 2 * v) * Real.pi ≠ 0 :=
    mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero'
  have hg := gammaBinom_half_ne_zero hv
  have e1 : ∑ k ∈ Icc m r, (-1) ^ q k * g k * hJ (2 * (u - q k) + v) v =
      (2 ^ (-2 * u - 2 * v) * Real.pi) * (gammaBinom v (v / 2) *
        ∑ k ∈ Icc m r, (-1) ^ q k * g k * 2 ^ (2 * q k) *
          gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          (gammaBinom (u - q k + v) (v / 2))⁻¹) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hJ_shift_a]
    ring
  have e2 : ∑ k ∈ Icc s n, (-1) ^ p k * f k * hJ (2 * (u - p k) + v) (2 * p k + v) =
      (2 ^ (-2 * u - 2 * v) * Real.pi) * ∑ k ∈ Icc s n,
        (-1) ^ p k * f k * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hJ_shift_b]
    ring
  rw [e1, e2] at key
  have h2 := mul_left_cancel₀ hK key
  rw [h2, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

/-- **Alternating reciprocal generalized-binomial sums from a polynomial identity.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers, let
$f, g \colon \mathbb{N} \to \mathbb{C}$ and $p, q \colon \mathbb{N} \to \mathbb{N}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^{p(k)} = \sum_{k=m}^{r} g(k)\, t^{q(k)}
\quad \text{for all } t \in \mathbb{C},$$
and let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re} u - p(j) > -1$ for $s \le j \le n$ and $\operatorname{Re} u - q(j) > -1$ for
$m \le j \le r$. Then
$$\sum_{k=s}^{n} (-1)^{p(k)} f(k) \binom{u+v}{u-p(k)}^{-1}
= \frac{u+v+1}{v+1} \sum_{k=m}^{r} (-1)^{q(k)} g(k) \binom{u-q(k)+v+1}{v+1}^{-1}.$$

This is the paper's equation (34) corrected. The paper prints the last binomial as
$\binom{u-q(k)+1}{v+1}$; that is false (for the identity $1 = 1$, that is $f = g = 1$ and
$p = q = 0$, at $u = v = 1$ the left side is $1/2$ and the printed right side $3/2$), and the
paper's own proof (integration against $(1-x)^v$ with the Beta integral) gives the reading
stated here, which agrees with the printed one at $v = 0$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 9 (`integers-2026-A19-thm-9`). -/
private theorem sum_neg_one_pow_inv_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < u.re - p j)
    (hq : ∀ j ∈ Icc m r, -1 < u.re - q j) :
    ∑ k ∈ Icc s n, (-1) ^ p k * f k * (gammaBinom (u + v) (u - p k))⁻¹ =
      (u + v + 1) / (v + 1) *
        ∑ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (u - q k + v + 1) (v + 1))⁻¹ := by
  rcases eq_or_ne (u + v + 1) 0 with h0 | h0
  · have hz : ∀ w : ℂ, gammaBinom (u + v) w = 0 := fun w ↦ by
      unfold gammaBinom; rw [h0, Complex.Gamma_zero, zero_div]
    simp [hz, h0]
  have hv1 : v + 1 ≠ 0 := ne_zero_of_re hv
  have hA : -1 < (2 * v + 1).re := re_two_mul_add_one hv
  have hpB : ∀ k ∈ Icc s n, -1 < (2 * u + 1 - 2 * p k).re := fun k hk ↦ by
    have := hp k hk; simp; linarith
  have hqB : ∀ k ∈ Icc m r, -1 < (2 * u + 1 - 2 * q k).re := fun k hk ↦ by
    have := hq k hk; simp; linarith
  have key := master_negInvS s n m r f g p q hP (2 * v + 1) (2 * u + 1) hA hpB hqB
  -- (gB(u+v, u-p))⁻¹ = (u+v+1) hJ(2v+1+2p, 2u+1-2p)
  have eL : ∀ k ∈ Icc s n, (gammaBinom (u + v) (u - p k))⁻¹ =
      (u + v + 1) * hJ (2 * v + 1 + 2 * p k) (2 * u + 1 - 2 * p k) := fun k hk ↦ by
    have h1 := hp k hk
    rw [hJ_eq_betaIntegral (re_add_two_mul_natCast hA _) (hpB k hk),
      show (2 * u + 1 - 2 * p k + 1) / 2 = u - p k + 1 by ring,
      show (2 * v + 1 + 2 * p k + 1) / 2 = v + p k + 1 by ring,
      Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith)
        (by simp; linarith [(Nat.cast_nonneg (p k) : (0 : ℝ) ≤ p k)])]
    unfold gammaBinom
    rw [inv_div, show u - p k + 1 + (v + p k + 1) = u + v + 1 + 1 by ring,
      Complex.Gamma_add_one _ h0, show u + v - (u - p k) + 1 = v + p k + 1 by ring]
    field_simp
  have eR : ∀ k ∈ Icc m r, (gammaBinom (u - q k + v + 1) (v + 1))⁻¹ =
      (v + 1) * hJ (2 * v + 1) (2 * u + 1 - 2 * q k) := fun k hk ↦ by
    have h1 := hq k hk
    rw [hJ_eq_betaIntegral hA (hqB k hk),
      show (2 * u + 1 - 2 * q k + 1) / 2 = u - q k + 1 by ring,
      show (2 * v + 1 + 1) / 2 = v + 1 by ring,
      Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith)]
    unfold gammaBinom
    rw [inv_div, show u - q k + 1 + (v + 1) = u - q k + v + 1 + 1 by ring,
      show u - q k + v + 1 - (v + 1) + 1 = u - q k + 1 by ring,
      Complex.Gamma_add_one (v + 1) hv1]
    ring
  have eL' : ∀ k ∈ Icc s n, (-1) ^ p k * f k * (gammaBinom (u + v) (u - p k))⁻¹ =
      (u + v + 1) * (f k * ((-1) ^ p k * hJ (2 * v + 1 + 2 * p k) (2 * u + 1 - 2 * p k))) :=
    fun k hk ↦ by rw [eL k hk]; ring
  have eR' : ∀ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (u - q k + v + 1) (v + 1))⁻¹ =
      (v + 1) * (g k * ((-1) ^ q k * hJ (2 * v + 1) (2 * u + 1 - 2 * q k))) :=
    fun k hk ↦ by rw [eR k hk]; ring
  rw [sum_congr rfl eL', sum_congr rfl eR', ← mul_sum, ← mul_sum, key]
  field_simp

/-- **Two-parameter generalized-binomial sums from a polynomial identity.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers, let
$f, g \colon \mathbb{N} \to \mathbb{C}$ and $p, q \colon \mathbb{N} \to \mathbb{N}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^{p(k)} = \sum_{k=m}^{r} g(k)\, t^{q(k)}
\quad \text{for all } t \in \mathbb{C},$$
and let $u, v$ be complex numbers with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$.
Then
$$\sum_{k=s}^{n} \frac{f(k)}{2^{2p(k)}} \binom{v}{v/2} \binom{2p(k)+u}{(2p(k)+u)/2}
\binom{(2p(k)+u+v)/2}{v/2}^{-1}
= \sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{2q(k)}} \binom{u}{u/2}
\binom{2q(k)+v}{(2q(k)+v)/2} \binom{(2q(k)+u+v)/2}{u/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 10 (`integers-2026-A19-thm-10`). -/
private theorem sum_two_param_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ (2 * p k) * gammaBinom v (v / 2) *
          gammaBinom (2 * p k + u) ((2 * p k + u) / 2) *
          (gammaBinom ((2 * p k + u + v) / 2) (v / 2))⁻¹ =
      ∑ k ∈ Icc m r,
        (-1) ^ q k * g k / 2 ^ (2 * q k) * gammaBinom u (u / 2) *
          gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom ((2 * q k + u + v) / 2) (u / 2))⁻¹ := by
  have key := master_half s n m r f g p q hP u v hu hv
  set c : ℂ := (2 : ℂ) ^ (-u - v) * Real.pi with hc
  have hc0 : c ≠ 0 := mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero'
  have eL : ∀ k ∈ Icc s n, f k / 2 ^ (2 * p k) * gammaBinom v (v / 2) *
      gammaBinom (2 * p k + u) ((2 * p k + u) / 2) *
      (gammaBinom ((2 * p k + u + v) / 2) (v / 2))⁻¹ = c⁻¹ * (f k * hJ (u + 2 * p k) v) := by
    intro k _
    unfold hJ
    rw [show -(u + 2 * (p k : ℂ)) - v = (-u - v) - ((2 * p k : ℕ) : ℂ) by push_cast; ring,
      two_cpow_sub_natCast, show u + 2 * (p k : ℂ) = 2 * p k + u by ring,
      gammaBinom_symm ((2 * p k + u + v) / 2) ((2 * p k + u) / 2),
      show (2 * (p k : ℂ) + u + v) / 2 - (2 * p k + u) / 2 = v / 2 by ring, hc]
    field_simp
  have eR : ∀ k ∈ Icc m r, (-1) ^ q k * g k / 2 ^ (2 * q k) * gammaBinom u (u / 2) *
      gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
      (gammaBinom ((2 * q k + u + v) / 2) (u / 2))⁻¹ =
        c⁻¹ * ((-1) ^ q k * g k * hJ u (v + 2 * q k)) := by
    intro k _
    unfold hJ
    rw [show -u - (v + 2 * (q k : ℂ)) = (-u - v) - ((2 * q k : ℕ) : ℂ) by push_cast; ring,
      two_cpow_sub_natCast, show v + 2 * (q k : ℂ) = 2 * q k + v by ring,
      show (u + (2 * (q k : ℂ) + v)) / 2 = (2 * q k + u + v) / 2 by ring, hc]
    field_simp
  rw [sum_congr rfl eL, sum_congr rfl eR, ← mul_sum, ← mul_sum, key]

/-- **Central binomial transform of a polynomial identity, even exponents at even indices.**
Let $s, n, m, r$ be natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and
$p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$.
Suppose that $q(2j)$ is even whenever $m \le 2j \le r$ and $q(2j+1)$ is odd whenever
$m \le 2j+1 \le r$. Then for every complex $v$ with $\operatorname{Re} v > -1$,

$$
\sum_{k=s}^{n} \frac{f(k)}{2^{p(k)}} \binom{2p(k)+v}{(2p(k)+v)/2} \binom{p(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+1)/2 \rfloor}^{\lfloor r/2 \rfloor} \frac{g(2k)}{2^{q(2k)}}
\binom{q(2k)}{q(2k)/2} \binom{(q(2k)+v)/2}{v/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 1 (`integers-2026-A19-thm-11`). -/
private theorem sum_gammaBinom_of_binomial_poly_identity_q_even (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hq_even : ∀ j, 2 * j ∈ Icc m r → Even (q (2 * j)))
    (hq_odd : ∀ j, 2 * j + 1 ∈ Icc m r → Odd (q (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ p k * gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (p k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 1) / 2) (r / 2),
        g (2 * k) / 2 ^ q (2 * k) * gammaBinom (q (2 * k)) ((q (2 * k) : ℂ) / 2) *
          (gammaBinom ((q (2 * k) + v) / 2) (v / 2))⁻¹ := by
  have key := master_cos s n m r f g p q hP v hv
  simp_rw [L_eq, K_eq] at key
  rw [sum_Icc_eq_sum_even m r _ (fun k hk hk' ↦ by
    obtain ⟨j, rfl⟩ := hk'
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hq_odd j hk)), mul_zero])] at key
  rw [← mul_right_inj' (c_ne_zero hv), mul_sum, mul_sum]
  convert key using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (hq_even k (by simp only [mem_Icc] at hk ⊢; omega))]
    ring

/-- **Central binomial sums from a polynomial identity: right exponents odd at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $q(2j)$ is odd whenever $m \le 2j \le r$, and $q(2j+1)$ is even whenever
$m \le 2j+1 \le r$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=s}^{n} \frac{f(k)}{2^{p(k)}} \binom{2p(k)+v}{(2p(k)+v)/2} \binom{p(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+2)/2 \rfloor}^{\lfloor (r+1)/2 \rfloor} \frac{g(2k-1)}{2^{q(2k-1)}}
\binom{q(2k-1)}{q(2k-1)/2} \binom{(q(2k-1)+v)/2}{v/2}^{-1}.
$$

This is equation (37) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 1 (`integers-2026-A19-thm-11`). -/
private theorem sum_gammaBinom_of_binomial_poly_identity_q_odd (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hq_odd : ∀ j, 2 * j ∈ Icc m r → Odd (q (2 * j)))
    (hq_even : ∀ j, 2 * j + 1 ∈ Icc m r → Even (q (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ p k * gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (p k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 2) / 2) ((r + 1) / 2),
        g (2 * k - 1) / 2 ^ q (2 * k - 1) *
          gammaBinom (q (2 * k - 1)) ((q (2 * k - 1) : ℂ) / 2) *
          (gammaBinom ((q (2 * k - 1) + v) / 2) (v / 2))⁻¹ := by
  have key := master_cos s n m r f g p q hP v hv
  simp_rw [L_eq, K_eq] at key
  rw [sum_Icc_eq_sum_odd m r _ (fun k hk hk' ↦ by
    obtain ⟨j, hj⟩ := hk'
    rw [show k = 2 * j by omega] at hk ⊢
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hq_odd j hk)), mul_zero])] at key
  rw [← mul_right_inj' (c_ne_zero hv), mul_sum, mul_sum]
  convert key using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have := hq_even (k - 1) (by simp only [mem_Icc]; omega)
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at this
    rw [ite_eq_left this]
    ring

/-- **Central binomial sums from a polynomial identity: left exponents even at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $p(2j)$ is even whenever $s \le 2j \le n$, and $p(2j+1)$ is odd whenever
$s \le 2j+1 \le n$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{q(k)}} \binom{2q(k)+v}{(2q(k)+v)/2}
\binom{q(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+1)/2 \rfloor}^{\lfloor n/2 \rfloor} \frac{(-1)^{p(2k)} f(2k)}{2^{p(2k)}}
\binom{p(2k)}{p(2k)/2} \binom{(p(2k)+v)/2}{v/2}^{-1}.
$$

This is equation (38) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 2 (`integers-2026-A19-thm-11`). -/
private theorem sum_gammaBinom_of_binomial_poly_identity_p_even (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hp_even : ∀ j, 2 * j ∈ Icc s n → Even (p (2 * j)))
    (hp_odd : ∀ j, 2 * j + 1 ∈ Icc s n → Odd (p (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ q k / 2 ^ q k * gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom (q k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 1) / 2) (n / 2),
        (-1) ^ p (2 * k) * f (2 * k) / 2 ^ p (2 * k) *
          gammaBinom (p (2 * k)) ((p (2 * k) : ℂ) / 2) *
          (gammaBinom ((p (2 * k) + v) / 2) (v / 2))⁻¹ := by
  have key := master_negcos s n m r f g p q hP v hv
  simp_rw [L_eq, K_eq] at key
  rw [sum_Icc_eq_sum_even s n _ (fun k hk hk' ↦ by
    obtain ⟨j, rfl⟩ := hk'
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hp_odd j hk)), mul_zero, mul_zero])] at key
  rw [← mul_right_inj' (c_ne_zero hv), mul_sum, mul_sum]
  convert key.symm using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (hp_even k (by simp only [mem_Icc] at hk ⊢; omega))]
    ring

/-- **Central binomial sums from a polynomial identity: left exponents odd at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $p(2j)$ is odd whenever $s \le 2j \le n$, and $p(2j+1)$ is even whenever
$s \le 2j+1 \le n$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{q(k)}} \binom{2q(k)+v}{(2q(k)+v)/2}
\binom{q(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+2)/2 \rfloor}^{\lfloor (n+1)/2 \rfloor}
\frac{(-1)^{p(2k-1)} f(2k-1)}{2^{p(2k-1)}}
\binom{p(2k-1)}{p(2k-1)/2} \binom{(p(2k-1)+v)/2}{v/2}^{-1}.
$$

This is equation (39) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 2 (`integers-2026-A19-thm-11`). -/
private theorem sum_gammaBinom_of_binomial_poly_identity_p_odd (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hp_odd : ∀ j, 2 * j ∈ Icc s n → Odd (p (2 * j)))
    (hp_even : ∀ j, 2 * j + 1 ∈ Icc s n → Even (p (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ q k / 2 ^ q k * gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom (q k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 2) / 2) ((n + 1) / 2),
        (-1) ^ p (2 * k - 1) * f (2 * k - 1) / 2 ^ p (2 * k - 1) *
          gammaBinom (p (2 * k - 1)) ((p (2 * k - 1) : ℂ) / 2) *
          (gammaBinom ((p (2 * k - 1) + v) / 2) (v / 2))⁻¹ := by
  have key := master_negcos s n m r f g p q hP v hv
  simp_rw [L_eq, K_eq] at key
  rw [sum_Icc_eq_sum_odd s n _ (fun k hk hk' ↦ by
    obtain ⟨j, hj⟩ := hk'
    rw [show k = 2 * j by omega] at hk ⊢
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr (hp_odd j hk)), mul_zero, mul_zero])] at key
  rw [← mul_right_inj' (c_ne_zero hv), mul_sum, mul_sum]
  convert key.symm using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    have := hp_even (k - 1) (by simp only [mem_Icc]; omega)
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at this
    rw [ite_eq_left this]
    ring

/-- **Central binomial transform of a polynomial identity with exponents $k$.** Let
$s, n, m, r$ be natural numbers and $f, g : \mathbb{N} \to \mathbb{C}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{k} = \sum_{k=m}^{r} g(k) t^{k}$ for every complex $t$. Then for
every real $v > -1$,

$$
\sum_{k=s}^{n} \frac{f(k)}{2^{k}} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+1)/2 \rfloor}^{\lfloor r/2 \rfloor} \frac{g(2k)}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{v/2}^{-1},
$$

where $\binom{2k}{k}$ is the central binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 3 (`integers-2026-A19-cor-3`). -/
private theorem sum_gammaBinom_of_poly_identity (s n m r : ℕ) (f g : ℕ → ℂ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ k = ∑ k ∈ Icc m r, g k * t ^ k)
    (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 1) / 2) (r / 2),
        g (2 * k) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) (v / 2))⁻¹ := by
  rw [sum_gammaBinom_of_binomial_poly_identity_q_even s n m r f g (fun k ↦ k) (fun k ↦ k) hP
    (fun j _ ↦ even_two_mul j) (fun j _ ↦ odd_two_mul_add_one j) v (re_ofReal_gt hv)]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  rw [gB_central_nat]

/-- **Alternating companion of a generalized-binomial sum from a polynomial identity in $1+t$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers and let
$f, g \colon \mathbb{N} \to \mathbb{C}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^k = \sum_{k=m}^{r} g(k)\, t^k \quad \text{for all } t \in \mathbb{C}.$$
Then for every real number $v > -1$,
$$\sum_{k=m}^{r} g(k)\, \frac{(-1)^k}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+1)/2 \rfloor}^{\lfloor n/2 \rfloor} \frac{f(2k)}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{v/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 3 (`integers-2026-A19-cor-3`). -/
private theorem sum_neg_one_pow_gammaBinom_of_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ k = ∑ k ∈ Icc m r, g k * t ^ k)
    (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ k / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 1) / 2) (n / 2),
        f (2 * k) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) (v / 2))⁻¹ := by
  rw [sum_gammaBinom_of_binomial_poly_identity_p_even s n m r f g (fun k ↦ k) (fun k ↦ k) hP
    (fun j _ ↦ even_two_mul j) (fun j _ ↦ odd_two_mul_add_one j) v (re_ofReal_gt hv)]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  rw [gB_central_nat, (even_two_mul k).neg_one_pow]
  ring

/-! ## Polynomial identities -/

/-- **Polynomial identity for reciprocal generalized binomial coefficients.** For every natural
number $n$ and all complex numbers $u, v, x$ with $\operatorname{Re} u > -1$ and
$\operatorname{Re} v > -1$,

$$
\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{k+u+v+1}{u+1}^{-1} (1-x)^{n-k}
= \frac{u+1}{v+1} \sum_{k=0}^{n} (-1)^{k} \binom{n}{k} \binom{k+u+v+1}{v+1}^{-1} x^{n-k},
$$

where $\binom{n}{k}$ is the ordinary binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 12 (`integers-2026-A19-thm-12`). -/
private theorem sum_inv_gammaBinom_one_sub_pow (n : ℕ) (u v x : ℂ) (hu : -1 < u.re)
    (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (u + 1))⁻¹ *
          (1 - x) ^ (n - k) =
      (u + 1) / (v + 1) *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (v + 1))⁻¹ * x ^ (n - k) := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n,
      (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) * (1 + t) ^ (fun k ↦ k) k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * x ^ (n - k) * t ^ (fun k ↦ k) k := by
    intro t
    rw [← range_eq_Icc_zero]
    calc ∑ k ∈ range (n + 1),
          (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) * (1 + t) ^ k
        = ((1 + t) + (-(1 - x))) ^ n := by
          rw [add_pow]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [show -(1 - x) = -1 * (1 - x) by ring, mul_pow]
          ring
      _ = (t + x) ^ n := by ring
      _ = _ := by
          rw [add_pow]
          exact sum_congr rfl fun k _ ↦ by ring
  have h := sum_inv_gammaBinom_of_binomial_poly_identity 0 n 0 n _ _ _ _ hP u v hu hv
  rw [← range_eq_Icc_zero] at h
  rw [show (∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) *
      (gammaBinom (k + u + v + 1) (u + 1))⁻¹ * (1 - x) ^ (n - k)) =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) *
        (gammaBinom (k + u + v + 1) (u + 1))⁻¹ from sum_congr rfl fun k _ ↦ by ring, h]
  congr 1
  exact sum_congr rfl fun k _ ↦ by ring

/-- **Generalized central binomial polynomial identity, alternating form.** Let $\binom{a}{b}$
denote the generalized binomial coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every
natural number $n$, every real $v > -1$ and every complex $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
(1-x)^{n-k} = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{-2k} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1} x^{n-2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 13 (`integers-2026-A19-thm-13`). -/
private theorem knuth_poly_gammaBinom_one_sub_pow (n : ℕ) (v : ℝ) (hv : -1 < v)
    (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ * (1 - x) ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ * x ^ (n - 2 * k) := by
  have h := sum_gammaBinom_of_poly_identity 0 n 0 n
    (fun k ↦ (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k))
    (fun k ↦ (n.choose k : ℂ) * x ^ (n - k)) (poly_id_one_sub n x) v hv
  rw [show (0 + 1) / 2 = 0 from rfl, ← range_eq_Icc_zero, ← range_eq_Icc_zero] at h
  rw [show (∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ *
        (1 - x) ^ (n - k)) = ∑ k ∈ range (n + 1),
      (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k) / 2 ^ k *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ from
    sum_congr rfl fun k _ ↦ by ring, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_symm_k]
  ring

/-- **A polynomial identity for weighted central binomial coefficients.** For every natural
number $n$ and every complex number $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \frac{1}{(k+2) 2^k} \binom{2k+2}{k+1} (1-x)^{n-k} =
\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{(k+1) 2^{2k}} \binom{2k}{k} x^{n-2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 4 (`integers-2026-A19-cor-4`). -/
private theorem sum_choose_centralBinom_succ_one_sub_pow (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / (k + 2) / 2 ^ k * ((2 * (k + 1)).choose (k + 1) : ℂ) *
          (1 - x) ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / (k + 1) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) * x ^ (n - 2 * k)
    := by
  have h := knuth_poly_gammaBinom_one_sub_pow n 2 (by norm_num) x
  simp only [Complex.ofReal_ofNat] at h
  rw [show (∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) / (k + 2) / 2 ^ k *
      ((2 * (k + 1)).choose (k + 1) : ℂ) * (1 - x) ^ (n - k)) =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k *
        gammaBinom (2 * k + 2) ((2 * k + 2) / 2) * (gammaBinom (k + 2) (2 / 2))⁻¹ *
        (1 - x) ^ (n - k) from sum_congr rfl fun k _ ↦ by rw [gB_v2_a, gB_v2_b]; ring, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_v2_c]
  ring

/-- **A two-parameter polynomial identity for generalized central binomial coefficients.**
Write $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ for the generalized binomial
coefficient of complex numbers $a, b$. For every natural number $n$ and all complex numbers
$u, v, x$ with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,
$$
\binom{v}{v/2} \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-2k} \binom{2k+u}{(2k+u)/2}
\binom{(2k+u+v)/2}{v/2}^{-1} (1-x)^{n-k}
= \binom{u}{u/2} \sum_{k=0}^{n} (-1)^{k} \binom{n}{k} 2^{-2k} \binom{2k+v}{(2k+v)/2}
\binom{(2k+u+v)/2}{u/2}^{-1} x^{n-k}.
$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 14 (`integers-2026-A19-thm-14`). -/
private theorem two_param_poly_gammaBinom_one_sub_pow (n : ℕ) (u v x : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    gammaBinom v (v / 2) *
        ∑ k ∈ range (n + 1),
          (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ (2 * k) *
            gammaBinom (2 * k + u) ((2 * k + u) / 2) *
            (gammaBinom ((2 * k + u + v) / 2) (v / 2))⁻¹ * (1 - x) ^ (n - k) =
      gammaBinom u (u / 2) *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℂ) / 2 ^ (2 * k) *
            gammaBinom (2 * k + v) ((2 * k + v) / 2) *
            (gammaBinom ((2 * k + u + v) / 2) (u / 2))⁻¹ * x ^ (n - k) := by
  have h := sum_two_param_gammaBinom_of_binomial_poly_identity 0 n 0 n
    (fun k ↦ (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k))
    (fun k ↦ (n.choose k : ℂ) * x ^ (n - k)) (fun k ↦ k) (fun k ↦ k) (poly_id_one_sub n x) u v hu hv
  rw [← range_eq_Icc_zero] at h
  rw [mul_sum, mul_sum]
  convert h using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · exact sum_congr rfl fun k _ ↦ by ring

/-- **Reflection symmetry of the Catalan polynomial sum.** Let $C_m = \binom{2m}{m}/(m+1)$
denote the $m$-th Catalan number. For every natural number $n$ and every complex $x$,
$$\sum_{k=0}^{n} (-1)^{n-k} 2^{-2k} \binom{n}{k} C_{k+1} (1-x)^{n-k} =
\sum_{k=0}^{n} (-1)^k 2^{-2k} \binom{n}{k} C_{k+1} x^{n-k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Corollary 5 (`integers-2026-A19-cor-5`). -/
private theorem sum_catalan_succ_choose_one_sub_pow_symm (n : ℕ) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) *
          (1 - x) ^ (n - k) =
      ∑ k ∈ range (n + 1),
        (-1) ^ k / 2 ^ (2 * k) * (n.choose k : ℂ) * (catalan (k + 1) : ℂ) * x ^ (n - k) := by
  have h := two_param_poly_gammaBinom_one_sub_pow n 2 2 x (by norm_num) (by norm_num)
  have e2 : gammaBinom (2 : ℂ) (2 / 2) = 2 := by
    have := gB_v2_b 0; simpa using this
  have ed : ∀ k : ℕ, gammaBinom ((2 * (k : ℂ) + 2 + 2) / 2) (2 / 2) = (k : ℂ) + 2 := fun k ↦ by
    rw [show (2 * (k : ℂ) + 2 + 2) / 2 = k + 2 by ring, gB_v2_b]
  simp only [e2, ed, gB_v2_a] at h
  have h2 := mul_left_cancel₀ (two_ne_zero) h
  convert h2 using 1
  · exact sum_congr rfl fun k _ ↦ by rw [catalan_succ_eq]; ring
  · exact sum_congr rfl fun k _ ↦ by rw [catalan_succ_eq]; ring

/-- **Generalized central binomial polynomial identity, Bernstein form.** Let $\binom{a}{b}$
denote the generalized binomial coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every
natural number $n$, every real $v > -1$ and every complex $x$,
$$\sum_{k=0}^{n} \binom{n}{k} 2^{-k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1} (1-x)^k
x^{n-k} = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{-2k} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1} (1-x)^{2k}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 15 (`integers-2026-A19-thm-15`). -/
private theorem knuth_poly_gammaBinom_mul_pow (n : ℕ) (v : ℝ) (hv : -1 < v) (x : ℂ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ * (1 - x) ^ k * x ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ * (1 - x) ^ (2 * k) := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * (1 - x) ^ k * x ^ (n - k) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * (1 - x) ^ k * t ^ k := by
    intro t
    rw [← range_eq_Icc_zero]
    calc ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (1 - x) ^ k * x ^ (n - k) * (1 + t) ^ k
        = ((1 - x) * (1 + t) + x) ^ n := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      _ = ((1 - x) * t + 1) ^ n := by ring
      _ = _ := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by rw [mul_pow, one_pow]; ring
  have h := sum_gammaBinom_of_poly_identity 0 n 0 n _ _ hP v hv
  rw [show (0 + 1) / 2 = 0 from rfl, ← range_eq_Icc_zero, ← range_eq_Icc_zero] at h
  rw [show (∑ k ∈ range (n + 1), (n.choose k : ℂ) / 2 ^ k *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ *
        (1 - x) ^ k * x ^ (n - k)) = ∑ k ∈ range (n + 1),
      (n.choose k : ℂ) * (1 - x) ^ k * x ^ (n - k) / 2 ^ k *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ from
    sum_congr rfl fun k _ ↦ by ring, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_symm_k]
  ring

/-! ## More combinatorial identities -/

/-- **Alternating sum of reciprocal generalized binomial coefficients.** For every natural
number $n$ and all complex numbers $u, v$ with $\operatorname{Re} u > -1$ and
$\operatorname{Re} v > -1$,

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{k+u+v+1}{u+1}^{-1}
= \frac{u+1}{v+1} \binom{n+u+v+1}{v+1}^{-1},
$$

where $\binom{n}{k}$ is the ordinary binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 16 (`integers-2026-A19-thm-16`). -/
private theorem sum_neg_one_pow_choose_inv_gammaBinom (n : ℕ) (u v : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) / (v + 1) * (gammaBinom (n + u + v + 1) (v + 1))⁻¹ := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (-1) ^ k * (n.choose k : ℂ) * (1 + t) ^ (fun k ↦ k) k =
      ∑ k ∈ Icc n n, (-1) ^ k * t ^ (fun k ↦ k) k := by
    intro t
    rw [← range_eq_Icc_zero, Icc_self, sum_singleton]
    exact sum_neg_one_pow_choose_one_add_pow n t
  have h := sum_inv_gammaBinom_of_binomial_poly_identity 0 n n n _ _ _ _ hP u v hu hv
  rw [Icc_self, sum_singleton, ← range_eq_Icc_zero] at h
  rw [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **One-parameter extension of the alternating sum of $\binom{n}{k} 2^{n-2k} \binom{2k}{k}$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. For every natural number $n$ and every real
number $v > -1$, the following identity holds in $\mathbb{C}$:
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^n}{2^{2k}} \binom{2k+v}{(2k+v)/2}
\binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{2^{2k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 17 (`integers-2026-A19-thm-17`). -/
private theorem sum_neg_one_pow_choose_two_pow_gammaBinom (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (-1) ^ k * (n.choose k : ℂ) * 2 ^ (n - k) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (-1) ^ k * (n.choose k : ℂ) * t ^ k := by
    intro t
    rw [← range_eq_Icc_zero]
    calc ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * 2 ^ (n - k) * (1 + t) ^ k
        = (-(1 + t) + 2) ^ n := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by
            rw [show -(1 + t) = -1 * (1 + t) by ring, mul_pow]; ring
      _ = (-t + 1) ^ n := by ring
      _ = _ := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by
            rw [show -t = -1 * t by ring, mul_pow, one_pow]; ring
  have h := sum_gammaBinom_of_poly_identity 0 n 0 n _ _ hP v hv
  rw [show (0 + 1) / 2 = 0 from rfl, ← range_eq_Icc_zero, ← range_eq_Icc_zero] at h
  rw [show (∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹) =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * 2 ^ (n - k) / 2 ^ k *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ from
    sum_congr rfl fun k hk ↦ by
      rw [show (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k by
        rw [← pow_add, Nat.sub_add_cancel (by simp at hk; omega)]]
      field_simp; ring, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_symm_k, (even_two_mul k).neg_one_pow]
  ring

/-- **Binomial transform of generalized central binomial ratios.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{n} \binom{n}{k} \frac{1}{2^k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{2^n}{2^{4k}} \binom{2k}{k}
\binom{(2k+v)/2}{k}^{-1}.
$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 17 (`integers-2026-A19-thm-17`). -/
private theorem sum_choose_two_pow_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * 2 ^ n / 2 ^ (4 * k) * ((2 * k).choose k : ℂ) *
          (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * 2 ^ (n - k) * t ^ k := by
    intro t
    rw [← range_eq_Icc_zero]
    calc ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (1 + t) ^ k = ((1 + t) + 1) ^ n := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by ring
      _ = (t + 2) ^ n := by ring
      _ = _ := by rw [add_pow]; exact sum_congr rfl fun k _ ↦ by ring
  have h := sum_gammaBinom_of_poly_identity 0 n 0 n _ _ hP v hv
  rw [show (0 + 1) / 2 = 0 from rfl, ← range_eq_Icc_zero, ← range_eq_Icc_zero] at h
  rw [h]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [gB_symm_k, show (2 : ℂ) ^ n = 2 ^ (n - 2 * k) * 2 ^ (2 * k) by
    rw [← pow_add, Nat.sub_add_cancel (by simp at hk; omega)], show 4 * k = 2 * k + 2 * k by ring,
    pow_add]
  field_simp

/-- **Alternating binomial sum of Catalan numbers.** For every natural number $n$, in the
rational numbers

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2k+1}{k+2} \cdot \frac{2^{n+1}}{2^{2k}} C_k
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{C_k}{2^{2k}},
$$

where $C_k = \binom{2k}{k}/(k+1)$ is the $k$-th Catalan number.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 3 (`integers-2026-A19-prop-3`). -/
public theorem sum_neg_one_pow_choose_two_pow_catalan (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (2 * k + 1) / (k + 2) *
        2 ^ (n + 1) / 2 ^ (2 * k) * catalan k =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) / 2 ^ (2 * k) * catalan k := by
  have h := sum_neg_one_pow_choose_two_pow_gammaBinom n 2 (by norm_num)
  simp only [Complex.ofReal_ofNat, gB_v2_a, gB_v2_b, gB_v2_c, choose_succ_central_eq] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [show (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * (2 * k + 1) / (k + 2) *
      2 ^ (n + 1) / 2 ^ (2 * k) * catalan k) =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * 2 ^ n / 2 ^ (2 * k) *
        (2 * (2 * k + 1) * (catalan k : ℂ)) * ((k : ℂ) + 2)⁻¹ from
    sum_congr rfl fun k _ ↦ by ring, h]
  exact sum_congr rfl fun k _ ↦ by rw [catalan_eq]; ring

/-- **One-parameter extension of the alternating sum of $\binom{n}{k} \binom{2k}{k}$.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. For every natural number $n$ and every real
number $v > -1$, the following identity holds in $\mathbb{C}$:
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{k+v}{v/2}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \binom{2k}{k} \binom{(2k+v)/2}{k}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 18 (`integers-2026-A19-thm-18`). -/
private theorem sum_neg_one_pow_sub_choose_gammaBinom (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom (k + v) (v / 2))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + v) / 2) k)⁻¹ := by
  have hP : ∀ t : ℂ, ∑ k ∈ Icc 0 n, (-1) ^ (n - k) * (n.choose k : ℂ) * 2 ^ k * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, (n.choose k : ℂ) * 2 ^ k * t ^ k := by
    intro t
    rw [← range_eq_Icc_zero]
    calc ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) * 2 ^ k * (1 + t) ^ k
        = (2 * (1 + t) + -1) ^ n := by
          rw [add_pow]; exact sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      _ = (2 * t + 1) ^ n := by ring
      _ = _ := by rw [add_pow]; exact sum_congr rfl fun k _ ↦ by rw [mul_pow, one_pow]; ring
  have h := sum_gammaBinom_of_poly_identity 0 n 0 n _ _ hP v hv
  rw [show (0 + 1) / 2 = 0 from rfl, ← range_eq_Icc_zero, ← range_eq_Icc_zero] at h
  rw [show (∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹) =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) * 2 ^ k / 2 ^ k *
        gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹ from
    sum_congr rfl fun k _ ↦ by field_simp, h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [gB_symm_k]
  field_simp

/-- **Alternating sum of $\binom{n}{k} 2^{2k}/(k+1)$.** For every natural number $n$, the
following identity holds in $\mathbb{Q}$:
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \frac{2^{2k}}{k+1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{2^{2k}}{2k+1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 6 (`integers-2026-A19-prop-6`). -/
private theorem sum_neg_one_pow_sub_choose_four_pow_div_succ (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * 2 ^ (2 * k) / (k + 1) =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * 2 ^ (2 * k) / (2 * k + 1) := by
  have h := sum_neg_one_pow_sub_choose_gammaBinom n 1 (by norm_num)
  simp only [Complex.ofReal_one] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  have eL : ∀ k ∈ range (n + 1),
      (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) * 2 ^ (2 * k) / ((k : ℂ) + 1) =
      (-1) ^ (n - k) * (n.choose k : ℂ) * gammaBinom (2 * k + 1) ((2 * k + 1) / 2) *
        (gammaBinom (k + 1) (1 / 2))⁻¹ := by
    intro k _
    rw [mul_assoc _ (gammaBinom _ _), gB_E, pow_mul]
    ring
  have eR : ∀ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℂ) * 2 ^ (2 * k) / (2 * (k : ℂ) + 1) =
      (n.choose (2 * k) : ℂ) * ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + 1) / 2) k)⁻¹ := by
    intro k _
    rw [show (2 * (k : ℂ) + 1) / 2 = k + 1 / 2 by ring, gB_half_j]
    have h1 : ((2 * k).choose k : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h2 : 2 * (k : ℂ) + 1 ≠ 0 := by norm_cast
    rw [pow_mul]
    field_simp
    ring
  rw [sum_congr rfl eL, sum_congr rfl eR]
  exact h

/-- **Even-index identity for generalized central binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=0}^{n} \binom{2n}{2k} \binom{2(n-k)}{n-k} \binom{2k+v}{(2k+v)/2}
\binom{(2n+v)/2}{n-k}^{-1}
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} 2^{2n-2k} \binom{2k}{k}
\binom{2k+v}{(2k+v)/2} \binom{(4k+v)/2}{k}^{-1}.
$$

This is equation (56) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 19 (`integers-2026-A19-thm-19`). -/
public theorem sum_choose_two_mul_gammaBinom_even (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        ((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹ =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℂ) * 2 ^ (2 * n - 2 * k) * ((2 * k).choose k : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom ((4 * k + v) / 2) k)⁻¹ := by
  have hv' := re_ofReal_gt hv
  have key := hJ_sum_eq (range (n + 1)) (range (n / 2 + 1))
    (fun k ↦ ((2 * n).choose (2 * k) : ℂ)) (fun j ↦ (n.choose (2 * j) : ℂ) * 4 ^ j)
    (fun k ↦ 2 * k) (fun k ↦ 2 * n - 2 * k) (fun j ↦ 2 * j) (fun j ↦ 2 * j) (v : ℂ) 0 hv'
    (by simp) (fun x _ ↦ even_part_pt n _ _ (by rw [cos_half_sq_eq]; ring))
  beta_reduce at key
  have hK : (2 : ℂ) ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (two_cpow_ne_zero _) pi_ne_zero') (pow_ne_zero _ two_ne_zero)
  have eL : ∀ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℂ) *
      hJ ((v : ℂ) + ((2 * k : ℕ) : ℂ)) (0 + ((2 * n - 2 * k : ℕ) : ℂ)) =
      2 ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) *
        (((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
          gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹) := by
    intro k hk
    rw [hJ_evenL n k (by rw [mem_range] at hk; omega)]
    ring
  have eR : ∀ j ∈ range (n / 2 + 1), (n.choose (2 * j) : ℂ) * 4 ^ j *
      hJ ((v : ℂ) + ((2 * j : ℕ) : ℂ)) (0 + ((2 * j : ℕ) : ℂ)) =
      2 ^ (-(v : ℂ)) * Real.pi / 2 ^ (2 * n) *
        ((n.choose (2 * j) : ℂ) * 2 ^ (2 * n - 2 * j) * ((2 * j).choose j : ℂ) *
          gammaBinom (2 * j + v) ((2 * j + v) / 2) * (gammaBinom ((4 * j + v) / 2) j)⁻¹) := by
    intro j hj
    rw [mem_range] at hj
    rw [hJ_evenR]
    have e1 : (2 : ℂ) ^ (2 * n) = 2 ^ (2 * n - 2 * j) * 2 ^ (2 * j) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have e2 : (2 : ℂ) ^ (4 * j) = 2 ^ (2 * j) * 2 ^ (2 * j) := by rw [← pow_add]; ring_nf
    have e3 : (4 : ℂ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    have h2 : (2 : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h3 : (2 : ℂ) ^ (2 * n - 2 * j) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [e1, e2, e3]
    field_simp
  rw [sum_congr rfl eL, sum_congr rfl eR, ← mul_sum, ← mul_sum] at key
  exact mul_left_cancel₀ hK key


end

end MetaMathlibExt
