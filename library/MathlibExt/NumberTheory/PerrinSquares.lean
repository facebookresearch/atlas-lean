/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import MathlibExt.NumberTheory.PerrinZeroUnique
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perrin squares

The three roots of the Perrin cubic give a power-sum formula. The two nonreal roots
have equal norm, so away from the doubled index their contribution is too small to
bridge the gap between consecutive powers of the positive root.
-/

namespace MetaMathlibExt

private theorem perrin_real_root : ∃ a : ℝ, 13 / 10 < a ∧ a < 4 / 3 ∧ a ^ 3 = a + 1 := by
  let f (x : ℝ) := x ^ 3 - x - 1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h := intermediate_value_Icc (a := (13 / 10 : ℝ)) (b := 4 / 3) (by norm_num) hf.continuousOn
  obtain ⟨a, ha, hz⟩ := h (show (0 : ℝ) ∈ Set.Icc (f (13 / 10)) (f (4 / 3)) by
    constructor <;> norm_num [f])
  change a ^ 3 - a - 1 = 0 at hz
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, by linarith⟩ <;>
    rintro rfl <;> norm_num at hz

private theorem perrin_cubic_data {a : ℝ} (ha : 13 / 10 < a) (hroot : a ^ 3 = a + 1) :
    ∃ b c : ℂ, (a : ℂ) + b + c = 0 ∧ (a : ℂ) * b + b * c + c * a = -1 ∧
      (a : ℂ) * b * c = 1 ∧ ‖b‖ = ‖c‖ ∧ ‖b‖ ^ 2 * a = 1 := by
  let y := Real.sqrt (3 * a ^ 2 - 4) / 2
  have hy : y ^ 2 = (3 * a ^ 2 - 4) / 4 := by
    have hs := Real.sq_sqrt (x := 3 * a ^ 2 - 4) (by nlinarith [sq_nonneg (a - 13 / 10)])
    dsimp [y]
    linarith
  let b : ℂ := ⟨-a / 2, y⟩
  let c : ℂ := ⟨-a / 2, -y⟩
  have hbc : b * c = ((a ^ 2 - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, b, c] <;> nlinarith [hy]
  have hsum : b + c = -(a : ℂ) := by
    apply Complex.ext <;> simp [b, c]
  have habc : (a : ℂ) * b * c = 1 := by
    rw [mul_assoc, hbc, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    nlinarith [hroot]
  have hn : ‖b‖ ^ 2 = a ^ 2 - 1 := by
    rw [Complex.sq_norm]; simp [Complex.normSq_apply, b]; nlinarith
  refine ⟨b, c, ?_, ?_, habc, ?_, ?_⟩
  · rw [add_assoc, hsum]; ring
  · calc
      (a : ℂ) * b + b * c + c * a = a * (b + c) + b * c := by ring
      _ = -1 := by rw [hsum, hbc]; push_cast; ring
  · have hc : ‖c‖ ^ 2 = ‖b‖ ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply, b, c]
    nlinarith [norm_nonneg b, norm_nonneg c]
  · rw [hn]; nlinarith [hroot]

private theorem perrin_power_step {x : ℂ} (hx : x ^ 3 = x + 1) (k : ℕ) :
    x ^ (k + 3) = x ^ (k + 1) + x ^ k := by rw [pow_add, hx, pow_succ]; ring

private theorem perrin_root_sum {a b c : ℂ} (hs : a + b + c = 0)
    (ht : a * b + b * c + c * a = -1) (hp : a * b * c = 1) (n : ℕ) :
    (perrinSequence n : ℂ) = a ^ n + b ^ n + c ^ n := by
  have root (x y z : ℂ) (s : x + y + z = 0) (t : x*y + y*z + z*x = -1)
      (p : x*y*z = 1) : x ^ 3 = x + 1 := by
    linear_combination x ^ 2 * s - x * t + p
  have ha := root a b c hs ht hp
  have hb := root b c a (by linear_combination hs) (by linear_combination ht)
    (by linear_combination hp)
  have hc := root c a b (by linear_combination hs) (by linear_combination ht)
    (by linear_combination hp)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [perrinSequence]
    | 1 => simpa [perrinSequence] using hs.symm
    | 2 => norm_num [perrinSequence]; linear_combination -(a + b + c) * hs + 2 * ht
    | k + 3 =>
      rw [perrinSequence.eq_4, Nat.cast_add, ih (k + 1) (by omega), ih k (by omega),
        perrin_power_step ha, perrin_power_step hb, perrin_power_step hc]; ring

/-- The power sum of the reciprocal roots satisfies the backwards Perrin recurrence. -/
private theorem perrin_reverse_sum {x y z : ℂ} (hs : x + y + z = -1)
    (ht : x * y + y * z + z * x = 0) (hp : x * y * z = 1) (n : ℕ) :
    (perrinNeg n : ℂ) = x ^ n + y ^ n + z ^ n := by
  have step (u v w : ℂ) (s : u + v + w = -1) (t : u*v + v*w + w*u = 0)
      (p : u*v*w = 1) (k : ℕ) : u ^ (k + 3) = u ^ k - u ^ (k + 2) := by
    have hu : u ^ 3 = 1 - u ^ 2 := by linear_combination u ^ 2 * s - u * t + p
    rw [pow_add, hu, pow_add]; ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [perrinNeg]
    | 1 => simpa [perrinNeg] using hs.symm
    | 2 => norm_num [perrinNeg]; linear_combination -(x+y+z-1) * hs + 2 * ht
    | k + 3 =>
      rw [perrinNeg.eq_4, Int.cast_sub, ih k (by omega), ih (k + 2) (by omega),
        step x y z hs ht hp, step y z x (by linear_combination hs) (by linear_combination ht)
          (by linear_combination hp), step z x y (by linear_combination hs)
          (by linear_combination ht) (by linear_combination hp)]; ring

private theorem perrin_double {a b c : ℂ} (hs : a + b + c = 0)
    (ht : a * b + b * c + c * a = -1) (hp : a * b * c = 1) (m : ℕ) :
    (perrinSequence m : ℂ) ^ 2 = perrinSequence (2*m) + 2 * (perrinNeg m : ℂ) := by
  have ht' : a*b*(b*c) + b*c*(c*a) + c*a*(a*b) = 0 := by linear_combination a*b*c*hs
  have hp' : a*b*(b*c)*(c*a) = 1 := by linear_combination (a*b*c+1)*hp
  rw [perrin_root_sum hs ht hp, perrin_root_sum hs ht hp, perrin_reverse_sum ht ht' hp']
  simp only [show 2*m = m*2 by omega, pow_mul, mul_pow]; ring

/-- Suppose $a$ is real and $b,c$ are complex with equal moduli. If $a+b+c=0$, $ab+bc+ca=-1$, and
$abc=1$, then the Perrin term at every natural index $n$ differs from $a^n$ by at most $2|b|^n$.
-/
public theorem perrin_error {a : ℝ} {b c : ℂ} (hs : (a : ℂ) + b + c = 0)
    (ht : (a : ℂ) * b + b * c + c * a = -1) (hp : (a : ℂ) * b * c = 1)
    (hc : ‖b‖ = ‖c‖) (n : ℕ) : |(perrinSequence n : ℝ) - a ^ n| ≤ 2 * ‖b‖ ^ n := by
  have h : (((perrinSequence n : ℝ) - a ^ n : ℝ) : ℂ) = b ^ n + c ^ n := by
    push_cast
    rw [perrin_root_sum hs ht hp]; ring
  have bound := norm_add_le (b ^ n) (c ^ n)
  rw [← h, Complex.norm_real, Real.norm_eq_abs, Complex.norm_pow, Complex.norm_pow, ← hc] at bound
  linarith

private theorem perrin_normalized_error {a d : ℝ} (ha : 13 / 10 < a) (hd : 0 ≤ d)
    (hr : d ^ 2 * a = 1) {m n : ℕ} (hm : 10 ≤ m) (hmn : m < n)
    (err : ∀ j, |(perrinSequence j : ℝ) - a ^ j| ≤ 2 * d ^ j)
    (he : perrinSequence n = perrinSequence m ^ 2) :
    |a ^ n / a ^ (2 * m) - 1| ≤
      2 * (10 / 13 : ℝ) ^ 20 + 4 * (10 / 13 : ℝ) ^ 15 + 4 * (10 / 13 : ℝ) ^ 30 := by
  let q : ℝ := 10 / 13
  have ha' : 0 < a := by linarith
  have hq : 0 ≤ q := by norm_num [q]
  have hi : a⁻¹ ≤ q := by rw [inv_eq_one_div, div_le_iff₀ ha']; dsimp [q]; linarith
  have hd2 : d ^ 2 = a⁻¹ := (eq_inv_of_mul_eq_one_left hr)
  have hd1 : d ≤ 1 := by nlinarith [hd2.trans_le hi, show q < 1 by norm_num [q]]
  let t := (a ^ m)⁻¹
  let e := (perrinSequence m : ℝ) - a ^ m
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ q ^ 10 := calc
    _ = (a⁻¹) ^ m := (inv_pow a m).symm
    _ ≤ q ^ m := pow_le_pow_left₀ (by positivity) hi _
    _ ≤ q ^ 10 := pow_le_pow_of_le_one hq (by norm_num [q]) hm
  have hd10 : d ^ m ≤ q ^ 5 := calc
    _ ≤ d ^ 10 := pow_le_pow_of_le_one hd hd1 hm
    _ = (d ^ 2) ^ 5 := by ring
    _ ≤ q ^ 5 := pow_le_pow_left₀ (sq_nonneg d) (hd2.trans_le hi) _
  have het : |e * t| ≤ 2 * q ^ 15 := calc
    _ = |e| * t := by rw [abs_mul, abs_of_nonneg ht0]
    _ ≤ (2 * q ^ 5) * q ^ 10 := mul_le_mul ((err m).trans (by linarith)) ht ht0 (by positivity)
    _ = _ := by ring
  have hnt : |(a ^ n - perrinSequence n) * t ^ 2| ≤ 2 * q ^ 20 := calc
    _ = |(perrinSequence n : ℝ) - a ^ n| * t ^ 2 := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg t)]
    _ ≤ 2 * (q ^ 10) ^ 2 := mul_le_mul ((err n).trans (by
        have hnm := pow_le_pow_of_le_one hd hd1 hmn.le
        have hdm := pow_le_one₀ hd hd1 (n := m)
        linarith)) (pow_le_pow_left₀ ht0 ht 2)
        (sq_nonneg t) (by norm_num)
    _ = _ := by ring
  have eqn : a ^ n / a ^ (2 * m) - 1 =
      (a ^ n - perrinSequence n) * t ^ 2 + (2 * (e*t) + (e*t)^2) := by
    dsimp [e, t]; rw [he, Nat.cast_pow, Nat.mul_comm 2 m, pow_mul]; field_simp; ring
  rw [eqn]
  calc
    _ ≤ |(a ^ n - perrinSequence n) * t ^ 2| + (|2 * (e*t)| + |(e*t)^2|) :=
      (abs_add_le ..).trans (add_le_add le_rfl (abs_add_le ..))
    _ ≤ 2 * q ^ 20 + (2 * (2 * q ^ 15) + (2 * q ^ 15) ^ 2) := by
      rw [abs_mul 2, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_pow]
      gcongr
    _ = _ := by dsimp [q]; ring

private theorem perrin_power_gap {a : ℝ} (ha : 13 / 10 < a) {n k : ℕ} (hn : n ≠ k) :
    3 / 13 < |a ^ n / a ^ k - 1| := by
  have ha' : 1 ≤ a := by linarith
  have pos : 0 < a ^ k := pow_pos (by linarith) _
  rcases lt_or_gt_of_ne hn with h | h
  · have hle := pow_le_pow_right₀ ha' (show n + 1 ≤ k by omega)
    rw [pow_succ] at hle
    have hr : a ^ n / a ^ k < 10 / 13 := by
      rw [div_lt_iff₀ pos]; nlinarith [mul_lt_mul_of_pos_left ha (pow_pos (by linarith : 0 < a) n)]
    rw [abs_of_neg (by linarith : a ^ n / a ^ k - 1 < 0)]; linarith
  · have hle := pow_le_pow_right₀ ha' (show k + 1 ≤ n by omega)
    rw [pow_succ] at hle
    have hr : a ≤ a ^ n / a ^ k := (le_div_iff₀ pos).2 (by linarith)
    rw [abs_of_pos (by linarith : 0 < a ^ n / a ^ k - 1)]; linarith

/-- After the early decrease at index four, consecutive Perrin terms are nondecreasing. -/
private theorem perrin_mono_step (n : ℕ) (hn : 4 ≤ n) :
    perrinSequence n ≤ perrinSequence (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < 7
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      rw [Nat.add_comm 3 k]
      change perrinSequence (k + 1) + perrinSequence k ≤
        perrinSequence (k + 2) + perrinSequence (k + 1)
      exact Nat.add_le_add (ih (k + 1) (by omega) (by omega)) (ih k (by omega) (by omega))

private theorem perrin_mono_tail {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) :
    perrinSequence i ≤ perrinSequence j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact ih.trans (perrin_mono_step j (by omega))

private theorem perrin_small {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hm' : m < 10)
    (he : perrinSequence n = perrinSequence m ^ 2) : n = 1 ∧ m = 1 := by
  have lim : perrinSequence m ^ 2 ≤ 144 := by interval_cases m <;> decide
  have hn' : n < 18 := by
    by_contra! hlo
    have h := perrin_mono_tail (i := 18) (by decide) hlo
    rw [show perrinSequence 18 = 158 by decide, he] at h; omega
  have tab : ∀ i : Fin 18, ∀ j : Fin 10, 0 < i.val → 0 < j.val →
      perrinSequence i.val = perrinSequence j.val ^ 2 → i.val = 1 ∧ j.val = 1 := by decide
  exact tab ⟨n, hn'⟩ ⟨m, hm'⟩ hn hm he

private theorem perrin_larger_index {n m : ℕ} (hm : 10 ≤ m)
    (he : perrinSequence n = perrinSequence m ^ 2) : m < n := by
  have hbig := perrin_mono_tail (i := 10) (by decide) hm
  rw [show perrinSequence 10 = 17 by decide] at hbig
  by_contra! h
  have hle : perrinSequence n ≤ perrinSequence m := by
    by_cases hs : 4 ≤ n
    · exact perrin_mono_tail hs h
    · have hsmall : perrinSequence n ≤ 3 := by interval_cases n <;> decide
      omega
  rw [he] at hle; nlinarith

/-- **Perrin numbers that are squares of Perrin numbers.** Let $R_n$ denote the $n$-th term of
the Perrin sequence. For positive integers $n$ and $m$, $R_n = R_m^2$ holds if and only if
$n = m = 1$ (where $R_1 = 0 = R_1^2$).

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Theorem 1
(`integers-2025-A70-thm-1`). -/
public theorem perrinSequence_eq_sq_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    perrinSequence n = perrinSequence m ^ 2 ↔ n = 1 ∧ m = 1 := by
  constructor
  · intro he
    by_cases hsmall : m < 10
    · exact perrin_small hn hm hsmall he
    have hlarge : 10 ≤ m := by omega
    have hmn := perrin_larger_index hlarge he
    obtain ⟨a, ha, _, hroot⟩ := perrin_real_root
    obtain ⟨b, c, hs, ht, hp, hc, hd⟩ := perrin_cubic_data ha hroot
    by_cases h : n = 2 * m
    · have hdouble := perrin_double hs ht hp m
      rw [← h, he, Nat.cast_pow] at hdouble
      have hz : (perrinNeg m : ℂ) = 0 := by linear_combination -(hdouble / 2)
      exact False.elim ((perrin_zero_unique.2 m) (by exact_mod_cast hz))
    · have bound := perrin_normalized_error ha (norm_nonneg b) hd hlarge hmn
          (perrin_error hs ht hp hc) he
      have gap := perrin_power_gap ha h
      norm_num at bound
      linarith
  · rintro ⟨rfl, rfl⟩; decide

end MetaMathlibExt
