/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorGrid
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Separation of powers with rational traces

Let `z` have norm one and no positive power equal to one. Suppose `B` is a nonzero
integer and for each natural `r` there exists an integer equal to
`B^r (z^r + (z^r)⁻¹)`. For all sufficiently large `n`, the distance from `z^n`
to one exceeds `exp(-√n)`. Two extrapolations would otherwise produce too many
zeros of a nonzero auxiliary polynomial.
-/

open Real Filter

namespace MetaMathlibExt.Somer

private lemma two_passes {h n : ℕ} (hh : 1000 ≤ (h : ℝ))
    (he : 32 * (h : ℝ) ^ 13 ≤ exp h) (hn : 0 < n) (hne : (n : ℝ) ≤ exp h)
    {b : ℤ} (hb : b ≠ 0) (hb' : ‖(b : ℂ)‖ ^ (h ^ 3) ≤ exp ((h : ℝ) ^ 11))
    (x : ℕ → ℕ → ℤ) (y : ℕ → ℂ) (hy : Function.Injective y)
    (hxy : ∀ r r' s s', r < h ^ 7 → r' < h ^ 7 → x r s = x r' s' → r = r' ∧ s = s')
    (hx : ∀ r s : ℕ, ‖(x r s : ℂ) / n‖ ≤ (r : ℝ) + s)
    (hyn : ∀ r, ‖y r‖ ≤ 2) (hbt : ∀ r < h ^ 7, ∃ c : ℤ, (b : ℂ) * y r = c)
    (herr : ∀ r s : ℕ, r < h ^ 7 → ‖wave ((x r s : ℂ) / n) - y r‖ ≤
      8 * exp (-((h : ℝ) ^ 18))) : False := by
  have h1 : 1 ≤ (h : ℝ) := by linarith
  have hn1 : 0 < h := by exact_mod_cast h1
  have le67 := Nat.pow_le_pow_right hn1 (show 6 ≤ 7 by decide)
  have le37 := Nat.pow_le_pow_right hn1 (show 3 ≤ 7 by decide)
  have le710 := Nat.pow_le_pow_right hn1 (show 7 ≤ 10 by decide)
  have hin {r s j : ℕ} (hr : r < h ^ j) (hs : s < h ^ j) :
      ‖(x r s : ℂ) / n‖ ≤ 2 * (h : ℝ) ^ j := by
    refine (hx r s).trans ?_
    rw [two_mul]
    exact add_le_add (by exact_mod_cast hr.le) (by exact_mod_cast hs.le)
  let X (k : ℕ) (i : Fin k × Fin k) := x i.1.val i.2.val
  let Y (k : ℕ) (i : Fin k × Fin k) := y i.1.val
  have hsize (i : Fin (h ^ 6) × Fin (h ^ 6)) : ‖(X (h ^ 6) i : ℂ)‖ ≤ exp (2 * h : ℝ) := by
    have hsub := hin i.1.isLt i.2.isLt
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at hsub
    rw [two_mul, exp_add]
    have h6 : 2 * (h : ℝ) ^ 6 ≤ exp h := by
      have hpos : 0 ≤ (h : ℝ) ^ 13 := by positivity
      linarith [pow_le_pow_right₀ h1 (show 6 ≤ 13 by decide)]
    exact hsub.trans (mul_le_mul h6 hne (by positivity) (by positivity))
  have hc : 2 * Fintype.card (Fin (h ^ 6) × Fin (h ^ 6)) ≤ h ^ 10 * h ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, ← pow_add]
    have hh2 : 2 ≤ h := by exact_mod_cast (show 2 ≤ (h : ℝ) by linarith)
    exact (Nat.mul_le_mul_right (h ^ 12) hh2).trans_eq (pow_succ' h 12).symm
  obtain ⟨a, ha, hzero, ha'⟩ := exists_auxiliary (X (h ^ 6)) (Y (h ^ 6)) hb
    (fun i ↦ hbt _ (i.1.isLt.trans_le le67))
    (by rw [Fintype.card_prod, Fintype.card_fin]; positivity) hc
    (one_le_exp (by positivity)) (by norm_num : (1 : ℝ) ≤ 2) hsize (fun i ↦ hyn _)
  have hab (i) := (ha' i).trans (coefficient_bound hh he hb')
  have pass {k j : ℕ} (hk : k ≤ 7) (hkj : k ≤ j) (hj : j ≤ 10)
      (hm : 12 ≤ k + k) (hm' : k + k ≤ 14)
      (hg : 10 * (h : ℝ) ^ 11 + (h : ℝ) ^ 3 * (8 * (16 * (2 * (h : ℝ) ^ j))) ≤
        (h : ℝ) ^ (k + k) / 2)
      (hv : ∀ r s, r < h ^ k → s < h ^ k → evaluate a (x r s) (y r) = 0)
      (r s : ℕ) (hr : r < h ^ 7) (hr' : r < h ^ j) (hs : s < h ^ j) :
      evaluate a (x r s) (y r) = 0 := by
    have hk' := Nat.pow_le_pow_right hn1 hk
    have hj' := Nat.pow_le_pow_right hn1 hkj
    have heq : (Fintype.card (Fin (h ^ k) × Fin (h ^ k)) : ℝ) = (h : ℝ) ^ (k + k) := by
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.cast_pow]
    have hi : Function.Injective (X (h ^ k)) := by
      intro i l hil
      obtain ⟨e₁, e₂⟩ := hxy _ _ _ _ (i.1.isLt.trans_le hk') (l.1.isLt.trans_le hk') hil
      exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)
    exact grid_step hh he hn hne (d := 2 * (h : ℝ) ^ j) (by positivity)
      (by gcongr) (by rw [heq]; exact pow_le_pow_right₀ h1 hm)
      (by rw [heq]; exact pow_le_pow_right₀ h1 hm') (by rwa [heq]) hab hb hb'
      (X (h ^ k)) (Y (h ^ k)) hi
      (fun i ↦ hin (i.1.isLt.trans_le hj') (i.2.isLt.trans_le hj')) (fun i ↦ hyn _)
      (fun i ↦ herr _ _ (i.1.isLt.trans_le hk')) (fun i ↦ hv _ _ i.1.isLt i.2.isLt)
      (x r s) (y r) (hin hr' hs) (hyn r) (herr _ _ hr) (hbt r hr)
  have hg₁ : 10 * (h : ℝ) ^ 11 + (h : ℝ) ^ 3 * (8 * (16 * (2 * (h : ℝ) ^ 7))) ≤
      (h : ℝ) ^ (6 + 6) / 2 := by
    linarith only [pow_le_pow_right₀ h1 (show 10 ≤ 11 by decide),
      one_le_pow₀ (n := 11) h1, mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (h : ℝ) ^ 11)]
  have hg₂ : 10 * (h : ℝ) ^ 11 + (h : ℝ) ^ 3 * (8 * (16 * (2 * (h : ℝ) ^ 10))) ≤
      (h : ℝ) ^ (7 + 7) / 2 := by
    linarith only [pow_le_pow_right₀ h1 (show 11 ≤ 13 by decide),
      one_le_pow₀ (n := 13) h1, mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (h : ℝ) ^ 13)]
  have hfirst (r s) (hr : r < h ^ 7) (hs : s < h ^ 7) :=
    pass (k := 6) (j := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      hg₁ (fun _ _ h₁ h₂ ↦ hzero (⟨_, h₁⟩, ⟨_, h₂⟩)) r s hr hr hs
  have hsecond := pass (k := 7) (j := 10) le_rfl (by decide) le_rfl (by decide) le_rfl hg₂ hfirst
  apply ha
  refine eq_zero_of_evaluate_eq_zero a (fun r s ↦ (x r.val s.val : ℂ)) (fun r ↦ y r.val)
    ?_ (hy.comp Fin.val_injective) ?_
  · intro r s t e
    have hr := r.isLt.trans_le le37
    exact Fin.ext (hxy _ _ _ _ hr hr (Int.cast_injective e)).2
  · intro r s
    have hr := r.isLt.trans_le le37
    exact hsecond _ _ hr (hr.trans_le le710) s.isLt

private lemma no_return {h n : ℕ} (hh : 1000 ≤ (h : ℝ))
    (he : 32 * (h : ℝ) ^ 13 ≤ exp h) (hn : 0 < n) (hne : (n : ℝ) ≤ exp h) (hn' : h ^ 7 ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) (ho : ∀ k : ℕ, 0 < k → z ^ k ≠ 1)
    {B : ℤ} (hb : B ≠ 0) (hB : ‖(B : ℂ)‖ ≤ exp h)
    (ht : ∀ r, ∃ c : ℤ, (B : ℂ) ^ r * powerTrace z r = c)
    (hc : ‖z ^ n - 1‖ ≤ exp (-((h : ℝ) ^ 18))) : False := by
  have h1 : 1 ≤ (h : ℝ) := by linarith
  have h8 := one_le_pow₀ (n := 8) h1
  have hg : 1000 * (h : ℝ) ^ 8 ≤ (h : ℝ) ^ 18 := by
    have h9 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (h : ℝ) ^ 8)
    linarith [pow_le_pow_right₀ h1 (show 9 ≤ 18 by decide)]
  have hs : exp (-((h : ℝ) ^ 18)) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((h : ℝ) ^ 18)])
  obtain ⟨m, hm, he'⟩ := exists_mesh hz hn hs hc
  let x (r s : ℕ) := m * r + (n : ℤ) * s
  let b := B ^ (h ^ 7)
  have hb0 : b ≠ 0 := pow_ne_zero _ hb
  have hbn : ‖(b : ℂ)‖ ≤ exp ((h : ℝ) ^ 8) := by
    dsimp [b]; rw [Int.cast_pow, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) hB _).trans ?_
    rw [← exp_nat_mul, Nat.cast_pow]; exact le_of_eq (congrArg exp (by ring))
  have hb' : ‖(b : ℂ)‖ ^ (h ^ 3) ≤ exp ((h : ℝ) ^ 11) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hbn _).trans ?_
    rw [← exp_nat_mul, Nat.cast_pow]; exact le_of_eq (congrArg exp (by ring))
  have hbt (r) (hr : r < h ^ 7) : ∃ c : ℤ, (b : ℂ) * powerTrace z r = c := by
    obtain ⟨c, heq⟩ := ht r
    refine ⟨B ^ (h ^ 7 - r) * c, ?_⟩
    dsimp [b]; push_cast
    rw [← heq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le]
  have hinj := powerTrace_injective (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) ho
  refine two_passes hh he hn hne hb0 hb' x (powerTrace z) hinj ?_ ?_
    (norm_powerTrace_le hz) hbt (fun r s hr ↦ he' r s (hr.le.trans hn'))
  · intro r t s u hr ht' heq
    have h₁ := he' r s (hr.le.trans hn')
    have h₂ := he' t u (ht'.le.trans hn')
    change x r s = x t u at heq
    rw [show m * r + (n : ℤ) * s = m * t + (n : ℤ) * u from heq] at h₁
    have heps : ‖(b : ℂ)‖ * (8 * exp (-((h : ℝ) ^ 18)) + 8 * exp (-((h : ℝ) ^ 18))) < 1 := by
      refine (mul_le_mul_of_nonneg_right hbn (by positivity)).trans_lt ?_
      rw [show ∀ a : ℝ, 8 * a + 8 * a = 16 * a from fun a ↦ by ring, mul_left_comm,
        ← exp_add, ← sub_eq_add_neg, exp_sub, ← mul_div_assoc, div_lt_iff₀ (exp_pos _)]
      have hv : 16 < exp ((h : ℝ) ^ 18 - (h : ℝ) ^ 8) := by
        linarith [add_one_le_exp ((h : ℝ) ^ 18 - (h : ℝ) ^ 8)]
      rw [exp_sub, lt_div_iff₀ (exp_pos _)] at hv; linarith
    have hrt := hinj (eq_of_close_traces hb0 (hbt _ hr) (hbt _ ht') heps h₁ h₂)
    subst t
    refine ⟨rfl, ?_⟩
    exact_mod_cast mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
      (add_left_cancel heq : (n : ℤ) * s = n * (u : ℤ))
  · intro r s
    unfold x; push_cast
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) r)]

/-- Suppose a complex number `z` has norm one and no positive power equal to one.
Let `B` be a nonzero integer such that for every natural `r` there exists an integer
`c` with `B^r (z^r + (z^r)⁻¹) = c`. Then `|z^n - 1| > exp(-√n)` for all sufficiently
large `n`. -/
public theorem eventually_pow_sub_one_lower {z : ℂ} (hz : ‖z‖ = 1)
    (ho : ∀ k : ℕ, 0 < k → z ^ k ≠ 1) {B : ℤ} (hb : B ≠ 0)
    (ht : ∀ r, ∃ c : ℤ, (B : ℂ) ^ r * powerTrace z r = c) :
    ∀ᶠ n : ℕ in atTop, exp (-√(n : ℝ)) < ‖z ^ n - 1‖ := by
  let h (n : ℕ) := ⌈log (n : ℝ)⌉₊
  have th : Tendsto (fun n ↦ (h n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop (0 : ℕ), th.eventually (eventually_ge_atTop 1000),
    (tendsto_exp_div_pow_atTop 13 |>.comp th).eventually (eventually_ge_atTop 32),
    (tendsto_exp_div_pow_atTop 36 |>.comp th).eventually (eventually_ge_atTop (exp 1)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖(B : ℂ)‖)]
    with n hn hh he hf hB
  change 1000 ≤ (h n : ℝ) at hh
  change 32 ≤ exp (h n) / (h n : ℝ) ^ 13 at he
  change exp 1 ≤ exp (h n) / (h n : ℝ) ^ 36 at hf
  have hh' : 1 ≤ (h n : ℝ) := by linarith
  rw [le_div_iff₀ (by positivity)] at he hf
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) ≤ exp (h n) := by
    exact (exp_log (by positivity : 0 < (n : ℝ))).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _))
  have hl : (h n : ℝ) ^ 36 ≤ n := by
    apply le_of_mul_le_mul_left _ (exp_pos 1)
    refine hf.trans ?_
    conv_rhs => rhs; rw [← exp_log (by positivity : 0 < (n : ℝ))]
    rw [← exp_add, exp_le_exp, add_comm]
    exact (Nat.ceil_lt_add_one (log_nonneg hn1)).le
  have hn' : h n ^ 7 ≤ n := by
    exact_mod_cast (pow_le_pow_right₀ hh' (show 7 ≤ 36 by decide)).trans hl
  have hr : (h n : ℝ) ^ 18 ≤ √(n : ℝ) :=
    le_sqrt_of_sq_le (by rw [← pow_mul]; exact hl)
  exact lt_of_not_ge fun hc ↦ no_return hh he hn hne hn' hz ho hb (hB.trans hne) ht
    (hc.trans (exp_le_exp.mpr (neg_le_neg hr)))

end MetaMathlibExt.Somer
