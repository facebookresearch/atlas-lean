/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.LogarithmicCompletion
import MathlibExt.NumberTheory.ReciprocalSineSum

/-!
# A uniform bound for incomplete quadratic exponential sums

For prime `p` and a quadratic polynomial with leading coefficient nonzero modulo `p`, the
incomplete sum has norm less than `√p + √((2/π) p log p + p/2)` for every length `1 ≤ B ≤ p`.

## References

* [Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*
  (Corollary 6.1, p. 11)][cochrane2025explicit]
-/

namespace MetaMathlibExt

open Complex Finset
open ExponentialSumCompletion (sum_residues)
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

private noncomputable def variation (u : ZMod p → ℂ) : ℝ := ∑ x, ‖u (x + 1) - u x‖

private noncomputable def corrWeight (u : ZMod p → ℂ) (h x : ZMod p) : ℂ :=
  u (x + h) * conj (u x)

private lemma variation_corrWeight (u : ZMod p → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1 / 2) (h : ZMod p) :
    variation (corrWeight u h) ≤ variation u := by
  let d (x : ZMod p) := ‖u (x + 1) - u x‖
  have step (x : ZMod p) : ‖corrWeight u h (x + 1) - corrWeight u h x‖ ≤
      (1 / 2) * d x + d (x + h) * (1 / 2) := by
    have he : corrWeight u h (x + 1) - corrWeight u h x =
        u (x + 1 + h) * conj (u (x + 1) - u x) + (u (x + h + 1) - u (x + h)) * conj (u x) := by
      simp only [corrWeight, map_sub, add_right_comm x 1 h]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))
  have ht : ∑ x, d (x + h) = ∑ x, d x := Equiv.sum_comp (Equiv.addRight h) d
  apply (sum_le_sum fun x _ => step x).trans_eq
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ht]
  change _ = ∑ x, d x
  ring

-- A cyclic shift moves the finite difference from the character to its weight.
private lemma norm_char_sum_mul_chord (v : ZMod p → ℂ) (k : ZMod p) :
    ‖1 - ZMod.stdAddChar k‖ * ‖∑ x, v x * ZMod.stdAddChar (k * x)‖ ≤ variation v := by
  let e (x : ZMod p) := ZMod.stdAddChar (k * x)
  have shift (x : ZMod p) : e (x + 1) = ZMod.stdAddChar k * e x := by
    simp [e, mul_add, AddChar.map_add_eq_mul, mul_comm]
  have he : (1 - ZMod.stdAddChar k) * (∑ x, v x * e x) =
      ∑ x, (v (x + 1) - v x) * e (x + 1) := by
    simp only [sub_mul, one_mul, sum_sub_distrib]
    congr 1
    · exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => v x * e x)).symm
    · rw [mul_sum]
      exact sum_congr rfl fun x _ => by rw [shift]; ring
  rw [← norm_mul, he]
  apply (norm_sum_le _ _).trans_eq
  simp [variation, e, AddChar.norm_apply]

private lemma sum_even_residues (F : ZMod p → ℝ) (heven : ∀ h, F (-h) = F h)
    (m : ℕ) (hm : p = 2 * m + 1) :
    ∑ h, F h = F 0 + 2 * ∑ j ∈ Icc 1 m, F (j : ZMod p) := by
  rw [sum_residues, sum_range_eq_add_Ico _ (NeZero.pos p), Nat.cast_zero,
    ← sum_Ico_consecutive (fun j : ℕ => F (j : ZMod p)) (by omega : 1 ≤ m + 1)
      (by omega : m + 1 ≤ p), Ico_add_one_right_eq_Icc, two_mul]
  congr 2
  refine sum_nbij' (p - ·) (p - ·) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Ico, mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [mem_Icc, mem_Ico] at hj ⊢
    omega
  · intro j hj
    exact Nat.sub_sub_self (mem_Ico.mp hj).2.le
  · intro j hj
    exact Nat.sub_sub_self (by have := (mem_Icc.mp hj).2; omega)
  · intro j hj
    rw [Nat.cast_sub (mem_Ico.mp hj).2.le, ZMod.natCast_self, zero_sub, heven]

-- Pair the correlations at opposite shifts when expanding a norm square.
private lemma norm_sq_le_correlations (f : ZMod p → ℂ) (m : ℕ) (hm : p = 2 * m + 1) :
    ‖∑ x, f x‖ ^ 2 ≤ ‖∑ x, corrWeight f 0 x‖ +
      2 * ∑ j ∈ Icc 1 m, ‖∑ x, corrWeight f (j : ZMod p) x‖ := by
  have expand : (∑ x, f x) * conj (∑ x, f x) = ∑ h, ∑ x, corrWeight f h x := by
    rw [sum_comm, map_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [corrWeight, ← sum_mul]
    exact congrArg (· * conj (f x)) (Equiv.sum_comp (Equiv.addLeft x) f).symm
  have even (h : ZMod p) : ‖∑ x, corrWeight f (-h) x‖ = ‖∑ x, corrWeight f h x‖ := by
    rw [← Equiv.sum_comp (Equiv.addRight h) (corrWeight f (-h)),
      ← Complex.norm_conj (∑ x, corrWeight f h x)]
    simp [corrWeight, map_sum, mul_comm]
  calc
    _ = ‖(∑ x, f x) * conj (∑ x, f x)‖ := by rw [norm_mul, Complex.norm_conj, sq]
    _ ≤ ∑ h, ‖∑ x, corrWeight f h x‖ := expand ▸ norm_sum_le ..
    _ = _ := sum_even_residues _ even m hm

private noncomputable def phase (a b c : ℤ) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar ((a : ZMod p) * (x + 1) ^ 2 + (b : ZMod p) * (x + 1) + (c : ZMod p))

-- Differencing the quadratic phase gives a linear character of frequency `2 * a * h`.
private lemma norm_corr_phase (a b c : ℤ) (u : ZMod p → ℂ) (h : ZMod p) :
    ‖∑ x, corrWeight (fun t => u t * phase a b c t) h x‖ =
      ‖∑ x, corrWeight u h x * ZMod.stdAddChar ((2 * (a : ZMod p) * h) * x)‖ := by
  let C : ZMod p := a * h ^ 2 + (2 * a + b) * h
  have hx (x : ZMod p) : phase a b c (x + h) * conj (phase a b c x) =
      ZMod.stdAddChar C * ZMod.stdAddChar ((2 * (a : ZMod p) * h) * x) := by
    simp only [phase, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, C]
    congr 1
    ring
  have he (x : ZMod p) : corrWeight (fun t => u t * phase a b c t) h x =
      ZMod.stdAddChar C * (corrWeight u h x * ZMod.stdAddChar ((2 * (a : ZMod p) * h) * x)) := by
    simp only [corrWeight, map_mul]
    linear_combination u (x + h) * conj (u x) * hx x
  simp_rw [he, ← mul_sum, norm_mul, AddChar.norm_apply, one_mul]

private lemma chord_int (z : ℤ) : ‖1 - ZMod.stdAddChar (z : ZMod p)‖ =
    2 * |Real.sin (Real.pi * z / p)| := by
  rw [norm_sub_rev, ZMod.stdAddChar_coe]
  have he : 2 * (Real.pi : ℂ) * I * z / p = I * ((2 * (Real.pi * z / p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * (Real.pi * z / p) / 2 = Real.pi * z / p by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma weighted_quadratic_bound [Fact p.Prime] (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ 2 * a)
    (m : ℕ) (hm : p = 2 * m + 1) (u : ZMod p → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1 / 2) :
    ‖∑ x, u x * phase a b c x‖ ^ 2 ≤ p / 4 + variation u *
      ∑ j ∈ Icc 1 m, 1 / |Real.sin (Real.pi * (2 * a : ℤ) * j / p)| := by
  let f (x : ZMod p) := u x * phase a b c x
  have diag : ‖∑ x, corrWeight f 0 x‖ ≤ p / 4 := by
    have hf (x) : ‖f x‖ ≤ 1 / 2 := by simpa [f, phase, AddChar.norm_apply] using hu x
    calc
      _ ≤ ∑ x : ZMod p, (1 / 2 : ℝ) * (1 / 2) := (norm_sum_le ..).trans (sum_le_sum fun x _ => by
        simpa only [corrWeight, add_zero, norm_mul, Complex.norm_conj] using
          mul_le_mul (hf x) (hf x) (norm_nonneg _) (by norm_num))
      _ = _ := by simp [ZMod.card]; ring
  have off (j : ℕ) (hj : j ∈ Icc 1 m) : 2 * ‖∑ x, corrWeight f (j : ZMod p) x‖ ≤
      variation u * (1 / |Real.sin (Real.pi * (2 * a : ℤ) * j / p)|) := by
    let k : ZMod p := 2 * (a : ZMod p) * j
    have hjp : j < p := by have := (mem_Icc.mp hj).2; omega
    have hj0 : (j : ZMod p) ≠ 0 := by
      intro hz
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hjp, ZMod.val_zero] at this
      have := (mem_Icc.mp hj).1
      omega
    have hk₀ : k ≠ 0 := mul_ne_zero (by
      simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) p).mp ha) hj0
    have hk : 0 < ‖1 - ZMod.stdAddChar k‖ := by
      apply norm_pos_iff.mpr
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, sub_ne_zero]
      exact ZMod.injective_stdAddChar.ne hk₀.symm
    have he : ‖1 - ZMod.stdAddChar k‖ = 2 * |Real.sin (Real.pi * (2 * a : ℤ) * j / p)| := by
      simpa [k, mul_assoc] using chord_int (p := p) ((2 * a) * j)
    have h := (norm_char_sum_mul_chord (corrWeight u j) k).trans (variation_corrWeight u hu j)
    rw [he] at hk h
    rw [norm_corr_phase, mul_one_div, le_div_iff₀ (by linarith only [hk])]
    linarith only [h]
  apply (norm_sq_le_correlations f m hm).trans
  apply add_le_add diag
  simpa only [mul_sum] using sum_le_sum off

-- Subtract half the constant function so that both summands have weight of norm one half.
private noncomputable def window (B : ℕ) (x : ZMod p) : ℂ :=
  if x.val < B then 1 / 2 else -(1 / 2)

omit [NeZero p] in
private lemma norm_window (B : ℕ) (x : ZMod p) : ‖window B x‖ ≤ 1 / 2 := by
  unfold window
  split <;> norm_num [norm_div]

-- The two ends of the interval are the only possible jumps, including at wraparound.
private lemma variation_window (B : ℕ) (hB : 1 ≤ B) : variation (window (p := p) B) ≤ 2 := by
  rw [variation, sum_residues]
  calc
    _ ≤ ∑ n ∈ range p, ((if n = B - 1 then 1 else 0 : ℝ) + if n = p - 1 then 1 else 0) := by
      refine sum_le_sum fun n hn => ?_
      have hjump := (norm_sub_le (window B ((n : ZMod p) + 1)) (window B (n : ZMod p))).trans
        (add_le_add (norm_window ..) (norm_window ..))
      split_ifs with hb hp hp
      · linarith
      · linarith
      · linarith
      · have hn' := mem_range.mp hn
        have hnext : ((n : ZMod p) + 1).val = n + 1 := by
          rw [← Nat.cast_add_one, ZMod.val_natCast_of_lt (by omega)]
        simp only [window, hnext, ZMod.val_natCast_of_lt hn',
          show n + 1 < B ↔ n < B by omega, sub_self, norm_zero, add_zero, le_refl]
    _ ≤ 2 := by simp [sum_add_distrib]; split_ifs <;> norm_num

-- For the positive half of the shifts it suffices to keep a coarse constant term.
omit [NeZero p] in
private lemma half_sum_bound (hp : p.Prime) (A : ℤ) (hA : ¬ (p : ℤ) ∣ A)
    (m : ℕ) (hm₁ : 1 ≤ m) (hm : p = 2 * m + 1) :
    (∑ j ∈ Icc 1 m, 1 / |Real.sin (Real.pi * A * j / p)|) <
      p / Real.pi * Real.log p + p / 2 := by
  have hm' : (p : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hlog : Real.log m ≤ Real.log p := Real.log_le_log (by positivity) (by linarith)
  have hterm : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by gcongr; linarith
  have hden : 0 < (p : ℝ) ^ 2 - m ^ 2 := by rw [hm']; nlinarith
  have hrem : (m : ℝ) * (m + 1) / ((p : ℝ) ^ 2 - m ^ 2) ≤ 1 / 3 := by
    rw [div_le_iff₀ hden, hm']
    nlinarith
  have h := sum_one_div_abs_sin_lt p hp A hA m hm₁ (by linarith)
  apply h.trans_le
  calc
    _ = p / Real.pi * (Real.log m + Real.eulerMascheroniConstant + 1 / (2 * m) +
        (m : ℝ) * (m + 1) / ((p : ℝ) ^ 2 - m ^ 2)) := by simp only [div_mul_eq_div_div]; ring
    _ ≤ p / Real.pi * (Real.log p + 3 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add_right
      calc
        _ = (p : ℝ) / 2 * (3 / Real.pi) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one Real.pi_pos).mpr Real.pi_gt_three.le)

private lemma sum_phase_range (a b c : ℤ) (B : ℕ) :
    ∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p) =
      ∑ n ∈ range B, phase a b c (n : ZMod p) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun x _ => ?_
  rw [← ZMod.stdAddChar_coe (N := p)]
  simp [phase, add_comm]

private lemma split_window (B : ℕ) (hB : B ≤ p) (F : ZMod p → ℂ) :
    ∑ n ∈ range B, F (n : ZMod p) = (∑ x, (1 / 2 : ℂ) * F x) + ∑ x, window B x * F x := by
  rw [← sum_add_distrib, sum_residues]
  have he (n : ℕ) (hn : n ∈ range p) : (1 / 2 : ℂ) * F n + window B (n : ZMod p) * F n =
      if n < B then F n else 0 := by
    simp only [window, ZMod.val_natCast_of_lt (mem_range.mp hn)]
    split <;> ring
  rw [sum_congr rfl he, ← sum_filter]
  congr 1
  ext n
  simp only [mem_range, mem_filter]
  omega

private lemma combine_squares {P L X Y : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hX : X ^ 2 ≤ P / 4) (hY : Y ^ 2 < L + 5 * P / 4) :
    X + Y < Real.sqrt P + Real.sqrt (L + P / 2) := by
  let r := Real.sqrt P
  let s := Real.sqrt (L + P / 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = P := Real.sq_sqrt hP
  have hs₂ : s ^ 2 = L + P / 2 := Real.sq_sqrt (by positivity)
  have hX' : X ≤ r / 2 := by nlinarith
  have hrs : r / 2 ≤ s := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hrs hr
  have hY' : Y < r / 2 + s := by nlinarith
  change X + Y < r + s
  linarith

public section

/-- **Uniform bound for incomplete quadratic exponential sums.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $a, b, c$ be integers with $p \nmid a$, and let $B$ be an integer
with $1 \le B \le p$. Then $\left|\sum_{x=1}^{B} e_p(a x^2 + b x + c)\right| <
\sqrt{p} + \sqrt{\frac{2}{\pi} p \log p + \frac{p}{2}}$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Corollary 6.1 (`integers-2025-A48-cor-6-1`). -/
public theorem norm_incomplete_quadratic_sum_lt_sqrt_add_sqrt (p : ℕ) (hp : p.Prime)
    (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) (B : ℕ) (hB₁ : 1 ≤ B) (hB₂ : B ≤ p) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ <
      Real.sqrt p + Real.sqrt (2 / Real.pi * p * Real.log p + p / 2) := by
  let prime : Fact p.Prime := ⟨hp⟩
  rw [sum_phase_range]
  have hlog := Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
  by_cases hp₂ : p = 2
  · have hlen : ‖∑ n ∈ range B, phase a b c (n : ZMod p)‖ ≤ B := by
      simpa [phase, AddChar.norm_apply] using
        norm_sum_le (range B) (fun n => phase a b c (n : ZMod p))
    have hB : (B : ℝ) ≤ 2 := by exact_mod_cast hB₂.trans_eq hp₂
    have hr : (1 : ℝ) < Real.sqrt p := (Real.lt_sqrt (by norm_num)).2 (by simp [hp₂])
    have hs : (1 : ℝ) ≤ Real.sqrt (2 / Real.pi * p * Real.log p + p / 2) := by
      apply Real.le_sqrt_of_sq_le
      have := mul_nonneg (show 0 ≤ 2 / Real.pi * (p : ℝ) by positivity) hlog
      norm_num [hp₂] at this ⊢
      linarith
    linarith
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp₂
  have hm₁ : 1 ≤ m := by have := hp.two_le; omega
  have ha₂ : ¬ (p : ℤ) ∣ 2 * a := by
    intro hd
    have h := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_right ha
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
      (Int.natCast_dvd_natCast.mp h)
  let K := ∑ j ∈ Icc 1 m, 1 / |Real.sin (Real.pi * (2 * a : ℤ) * j / p)|
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hK : K < p / Real.pi * Real.log p + p / 2 := half_sum_bound hp _ ha₂ m hm₁ hm
  rw [split_window B hB₂]
  apply (norm_add_le ..).trans_lt
  apply combine_squares (Nat.cast_nonneg p) (by positivity)
  · have h := weighted_quadratic_bound a b c ha₂ m hm (fun _ : ZMod p => (1 / 2 : ℂ))
        (fun _ => by norm_num [norm_div])
    simpa [variation] using h
  · have hw := weighted_quadratic_bound a b c ha₂ m hm (window B) (norm_window B)
    have hv := mul_le_mul_of_nonneg_right (variation_window (p := p) B hB₁) hK₀
    change _ ≤ (p : ℝ) / 4 + variation (window (p := p) B) * K at hw
    linear_combination hw + hv + 2 * hK

end

end MetaMathlibExt
