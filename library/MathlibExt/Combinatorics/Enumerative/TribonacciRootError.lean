/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TribonacciSequenceWithInitialValues001
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # The conjugate-root error in Tribonacci growth -/

namespace MetaMathlibExt

private lemma root_gt_one {a : ℝ} (h : a ^ 3 = a ^ 2 + a + 1) : 1 < a := by
  have pos : 0 < a := by
    by_contra! ha
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg a), sq_nonneg (a + 1 / 2)]
  by_contra! ha
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a)]

private lemma symmetric_roots {a : ℝ} {b : ℂ} (ha : a ^ 3 = a ^ 2 + a + 1)
    (hb : b ^ 3 = b ^ 2 + b + 1) (hi : b.im ≠ 0) :
    let c := (starRingEnd ℂ) b
    (a : ℂ) + b + c = 1 ∧ a * b + a * c + b * c = -1 ∧ a * b * c = 1 := by
  intro c
  have hA : (a : ℂ) ^ 3 = (a : ℂ) ^ 2 + a + 1 := by exact_mod_cast ha
  have hbA : b ≠ (a : ℂ) := fun h ↦ hi (by simp [h])
  have quad : b ^ 2 + (a - 1 : ℂ) * b + (a : ℂ) ^ 2 - a - 1 = 0 := by
    apply (mul_eq_zero.mp (show (b - a) * _ = 0 by linear_combination hb - hA)).resolve_left
      (sub_ne_zero.mpr hbA)
  have qc : c ^ 2 + (a - 1 : ℂ) * c + (a : ℂ) ^ 2 - a - 1 = 0 := by
    simpa [c] using congrArg (starRingEnd ℂ) quad
  have hbc : b ≠ c := fun h ↦ hi (Complex.conj_eq_iff_im.mp h.symm)
  have s : (a : ℂ) + b + c = 1 := by
    have h : (b - c) * ((a : ℂ) + b + c - 1) = 0 := by linear_combination quad - qc
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc))
  have p : b * c = (a : ℂ) ^ 2 - a - 1 := by linear_combination b * s - quad
  refine ⟨s, ?_, ?_⟩
  · linear_combination (a : ℂ) * s + p
  · rw [mul_assoc, p]; linear_combination hA

-- Power sums of the three pairwise products obey the reciprocal cubic, with integer seeds.
private lemma integer_powers {x y z : ℂ} (hs : x + y + z = -1)
    (hp : x * y + x * z + y * z = 1) (ht : x * y * z = 1) (n : ℕ) :
    ∃ m : ℤ, x ^ n + y ^ n + z ^ n = m := by
  have rx : x ^ 3 = 1 - x - x ^ 2 := by linear_combination x ^ 2 * hs - x * hp + ht
  have ry : y ^ 3 = 1 - y - y ^ 2 := by linear_combination y ^ 2 * hs - y * hp + ht
  have rz : z ^ 3 = 1 - z - z ^ 2 := by linear_combination z ^ 2 * hs - z * hp + ht
  induction n using tribonacci.induct with
  | case1 => exact ⟨3, by norm_num⟩
  | case2 => exact ⟨-1, by simpa using hs⟩
  | case3 => refine ⟨-1, ?_⟩; push_cast; linear_combination (x + y + z - 1) * hs - 2 * hp
  | case4 n h₂ h₁ h₀ =>
    obtain ⟨m, hm⟩ := h₀
    obtain ⟨m₁, h₁⟩ := h₁
    obtain ⟨m₂, h₂⟩ := h₂
    rw [show n.succ.succ.succ = n + 3 by rfl]
    refine ⟨m - m₁ - m₂, ?_⟩
    push_cast; rw [← hm, ← h₁, ← h₂]
    simp only [pow_add]; linear_combination x ^ n * rx + y ^ n * ry + z ^ n * rz

-- The real-root contribution disappears in the first difference; the two remaining modes
-- have the same recurrence and the same first three values as that difference.
private lemma error_formula {a b c : ℂ} (hs : a + b + c = 1)
    (hb : b ^ 3 = b ^ 2 + b + 1) (hc : c ^ 3 = c ^ 2 + c + 1) (n : ℕ) :
    ((tribonacci (n + 1) : ℂ) - a * tribonacci n) * (b - c) = b ^ n - c ^ n := by
  let D (k : ℕ) : ℂ := ((tribonacci (k + 1) : ℂ) - a * tribonacci k) * (b - c)
  change D n = _
  induction n using tribonacci.induct with
  | case1 => simp [D, tribonacci]
  | case2 => simp [D, tribonacci]
  | case3 => norm_num [D, tribonacci]; linear_combination -(b - c) * hs
  | case4 n h₂ h₁ h₀ =>
    have step : D (n + 3) = D (n + 2) + D (n + 1) + D n := by
      dsimp [D]; rw [tribonacci_add_three (n + 1), tribonacci_add_three n]; push_cast; ring
    rw [show n.succ.succ.succ = n + 3 by rfl, step, h₂, h₁, h₀]
    simp only [pow_add]; linear_combination c ^ n * hc - b ^ n * hb

-- If a non-real root had a purely imaginary positive power, the reciprocal-root trace
-- at that exponent would equal the strictly intermediate real number (1/a)^n.
private lemma real_power_ne_zero {a : ℝ} {b : ℂ} (ha : 1 < a)
    (s : (a : ℂ) + b + (starRingEnd ℂ) b = 1)
    (p : a * b + a * (starRingEnd ℂ) b + b * (starRingEnd ℂ) b = -1)
    (t : a * b * (starRingEnd ℂ) b = 1) (n : ℕ) : (b ^ n).re ≠ 0 := by
  let c := (starRingEnd ℂ) b
  have hprod : (a : ℂ) * (b * c) = 1 := by simpa only [← mul_assoc] using t
  have normprod : b * c = ((a⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (show (a : ℂ) ≠ 0 by exact_mod_cast (zero_lt_one.trans ha).ne')
    rw [hprod, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast (zero_lt_one.trans ha).ne')]
  cases n with
  | zero => simp
  | succ n =>
    intro eqn
    have opp : b ^ (n + 1) + c ^ (n + 1) = 0 := by
      rw [show c ^ (n + 1) = (starRingEnd ℂ) (b ^ (n + 1)) by simp [c], Complex.add_conj, eqn]
      simp
    have hp : a * b * (a * c) + a * b * (b * c) + a * c * (b * c) = 1 := by
      calc _ = ((a : ℂ) * b * c) * (a + b + c) := by ring
           _ = 1 := by rw [t, s, one_mul]
    have ht : a * b * (a * c) * (b * c) = 1 := by
      calc _ = ((a : ℂ) * b * c) ^ 2 := by ring
           _ = 1 := by rw [t, one_pow]
    obtain ⟨m, hm⟩ := integer_powers p hp ht (n + 1)
    rw [mul_pow, mul_pow, ← mul_add, opp, mul_zero, zero_add, normprod] at hm
    have e : (a⁻¹) ^ (n + 1) = (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < (a⁻¹) ^ (n + 1) := by positivity
    have hlt := pow_lt_one₀ (inv_nonneg.mpr (zero_lt_one.trans ha).le) (inv_lt_one_of_one_lt₀ ha)
      (Nat.succ_ne_zero n)
    rw [e] at hpos hlt
    have h₀ : 0 < m := by exact_mod_cast hpos
    have h₁ : m < 1 := by exact_mod_cast hlt
    omega

/-- **Tribonacci approximation error bound.** Let $T_0 = T_1 = 0$, $T_2 = 1$,
$T_{m+3} = T_{m+2} + T_{m+1} + T_m$ be the Tribonacci numbers, let $\alpha$ be the real root of
$x^3 = x^2 + x + 1$, and let $\beta$ be a non-real complex root of the same equation, with
$\gamma = \overline{\beta}$ the other non-real root. Then for every natural number $n$,

$$|T_{n+1} - \alpha T_n| < \frac{2 \alpha^{-n/2}}{|\beta - \gamma|}.$$

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4, [Lemma 2, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=8).
The authors choose the root with positive imaginary part and state the strict estimate; their
triangle-inequality calculation gives the weak bound. Strictness for either conjugate is proved
here. -/
public theorem abs_tribonacci_succ_sub_mul_lt (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (β : ℂ) (hβ : β ^ 3 = β ^ 2 + β + 1) (hβim : β.im ≠ 0) (n : ℕ) :
    |(tribonacci (n + 1) : ℝ) - α * tribonacci n|
      < 2 * α ^ (-(n : ℝ) / 2) / ‖β - (starRingEnd ℂ) β‖ := by
  let γ := (starRingEnd ℂ) β
  have hγ : γ ^ 3 = γ ^ 2 + γ + 1 := by simpa [γ] using congrArg (starRingEnd ℂ) hβ
  obtain ⟨s, p, t⟩ := symmetric_roots hα hβ hβim
  have ha := root_gt_one hα
  have hpos := zero_lt_one.trans ha
  have norm_eq : α * ‖β‖ ^ 2 = 1 := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] at t
    exact_mod_cast t
  have normsq : ‖β‖ ^ 2 = α⁻¹ := by
    apply mul_left_cancel₀ hpos.ne'; rwa [mul_inv_cancel₀ hpos.ne']
  have hb_norm : ‖β‖ = α ^ (-(1 : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hpos.le, Real.rpow_neg_one, ← Real.sqrt_inv, ← normsq,
      Real.sqrt_sq (norm_nonneg _)]
  have scale : ‖β ^ n‖ = α ^ (-(n : ℝ) / 2) := by
    rw [norm_pow, hb_norm, ← Real.rpow_mul_natCast hpos.le]; congr 1; ring
  have strict := Complex.abs_im_lt_norm.mpr (real_power_ne_zero ha s p t n)
  have denom : 0 < ‖β - γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    hβim (Complex.conj_eq_iff_im.mp h.symm))
  apply (lt_div_iff₀ denom).mpr
  have eqn := congrArg norm (error_formula (a := (α : ℂ)) (b := β) (c := γ) s hβ hγ n)
  rw [show γ ^ n = (starRingEnd ℂ) (β ^ n) by simp [γ], Complex.sub_conj (β ^ n)] at eqn
  have castErr : ((tribonacci (n + 1) : ℂ) - α * tribonacci n) =
      (((tribonacci (n + 1) : ℝ) - α * tribonacci n : ℝ) : ℂ) := by push_cast; rfl
  rw [castErr, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at eqn
  rw [eqn, ← scale]; linarith

end MetaMathlibExt
