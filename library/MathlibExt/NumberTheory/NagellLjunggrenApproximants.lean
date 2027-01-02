/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An explicit rational approximation bound for a cubic irrational

There is a root `z` of `111z − 111z³ − 1 + 9z²` between `0` and `1 / 100` such that
`|p − qz| q² > 40` for all integers `p, q` with `q > 10^410`.
-/

namespace MetaMathlibExt.NagellLjunggren

-- The two initial pairs (1, 111) and (0, 1) give denominators and numerators, respectively.
private def seq (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => 111 * (2 * (n : ℤ) + 3) * seq a b (n + 1) +
      3 * (9 * ((n : ℤ) + 1) ^ 2 - 1) * seq a b n

private def scale (m : ℕ) : ℕ := (6 * m).factorial / (3 * m).factorial * m.factorial

open Finset

private def rising (e : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (3 * n + e) * rising e n

private lemma rising_pos {e : ℕ} (he : 0 < e) (n : ℕ) : 0 < rising e n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [rising]; positivity

private lemma rising_dvd (e : ℕ) {m n : ℕ} (h : m ≤ n) : rising e m ∣ rising e n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih => rw [rising]; exact dvd_mul_of_dvd_right ih _

-- Coefficients of the homogeneous expansion on the antidiagonal j + k = n.
private def coef (j k : ℕ) :=
  (j + k).choose j * (rising 2 (j + k) / rising 2 j) * (rising 4 (j + k) / rising 4 k)

private def denom (j k : ℕ) := j.factorial * k.factorial * rising 2 j * rising 4 k
private def top (n : ℕ) := n.factorial * rising 2 n * rising 4 n

private theorem denom_pos (j k : ℕ) : 0 < denom j k := by
  unfold denom
  exact mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (rising_pos (by decide) _)) (rising_pos (by decide) _)

private lemma coef_spec (j k : ℕ) : coef j k * denom j k = top (j + k) := by
  have he := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ j + k)
  rw [Nat.add_sub_cancel_left] at he
  unfold coef denom top
  calc
    _ = ((j + k).choose j * j.factorial * k.factorial) *
        (rising 2 (j + k) / rising 2 j * rising 2 j) *
        (rising 4 (j + k) / rising 4 k * rising 4 k) := by ring
    _ = _ := by
      rw [he, Nat.div_mul_cancel (rising_dvd 2 (by omega : j ≤ j + k)),
        Nat.div_mul_cancel (rising_dvd 4 (by omega : k ≤ j + k))]

private lemma coef_steps (j k : ℕ) :
    let d := (j + k + 1) * (3 * (j + k) + 2) * (3 * (j + k) + 4)
    (j + 1) * (3 * j + 2) * coef (j + 1) k = d * coef j k ∧
    (k + 1) * (3 * k + 4) * coef j (k + 1) = d * coef j k := by
  have htop : top (j + k + 1) =
      (j + k + 1) * (3 * (j + k) + 2) * (3 * (j + k) + 4) * top (j + k) := by
    unfold top; rw [Nat.factorial_succ, rising, rising]; ring
  constructor
  · have hh : denom (j + 1) k = (j + 1) * (3 * j + 2) * denom j k := by
      unfold denom; rw [Nat.factorial_succ, rising]; ring
    apply Nat.eq_of_mul_eq_mul_right (denom_pos j k)
    rw [mul_assoc _ (coef j k), coef_spec, ← htop, show j + k + 1 = j + 1 + k by omega,
      ← coef_spec, hh]; ring
  · have hh : denom j (k + 1) = (k + 1) * (3 * k + 4) * denom j k := by
      unfold denom; rw [Nat.factorial_succ, rising]; ring
    apply Nat.eq_of_mul_eq_mul_right (denom_pos j k)
    rw [mul_assoc _ (coef j k), coef_spec, ← htop, show j + k + 1 = j + (k + 1) by omega,
      ← coef_spec, hh]; ring

section Sum

variable {R : Type*} [CommRing R] (x y : R)

private def weighted (n : ℕ) (f : R → R → R) :=
  ∑ t ∈ antidiagonal n, (coef t.1 t.2 : R) * x ^ t.1 * y ^ t.2 * f t.1 t.2

private def stepD (t : R) := t * (3 * t - 1) * (3 * t + 1)
private def leftD (t : R) := t * (3 * t - 1)
private def rightD (t : R) := t * (3 * t + 1)

private lemma left_step (n : ℕ) (f : R → R → R) :
    stepD ((n : R) + 1) * x * weighted x y n (fun j k => f (j + 1) k) =
      weighted x y (n + 1) (fun j k => leftD j * f j k) := by
  unfold weighted
  rw [Finset.Nat.sum_antidiagonal_succ, mul_sum]
  simp only [Nat.cast_zero, leftD, zero_mul, mul_zero, zero_add]
  apply sum_congr rfl
  rintro ⟨j, k⟩ h
  have hn : j + k = n := mem_antidiagonal.mp h
  have he := congrArg (fun z : ℕ => (z : R)) (coef_steps j k).1
  rw [hn] at he
  push_cast at he
  dsimp [stepD]; push_cast
  linear_combination -x ^ (j + 1) * y ^ k * f (j + 1) k * he

private lemma right_step (n : ℕ) (f : R → R → R) :
    stepD ((n : R) + 1) * y * weighted x y n (fun j k => f j (k + 1)) =
      weighted x y (n + 1) (fun j k => rightD k * f j k) := by
  unfold weighted
  rw [Finset.Nat.sum_antidiagonal_succ', mul_sum]
  simp only [Nat.cast_zero, rightD, zero_mul, mul_zero, zero_add]
  apply sum_congr rfl
  rintro ⟨j, k⟩ h
  have hn : j + k = n := mem_antidiagonal.mp h
  have he := congrArg (fun z : ℕ => (z : R)) (coef_steps j k).2
  rw [hn] at he
  push_cast at he
  dsimp [stepD]; push_cast
  linear_combination -x ^ j * y ^ (k + 1) * f j (k + 1) * he

private def total (n : ℕ) := weighted x y n (fun _ _ => 1)

private lemma total_step [IsDomain R] [CharZero R] (n : ℕ) :
    total x y (n + 2) = 3 * (2 * (n : R) + 3) * (x + y) * total x y (n + 1) -
      (9 * ((n : R) + 1) ^ 2 - 1) * (x - y) ^ 2 * total x y n := by
  let D := stepD ((n : R) + 1)
  let E := stepD (((n + 1 : ℕ) : R) + 1)
  let L := fun (j : R) (_ : R) => leftD j
  let H := fun (_ : R) (k : R) => rightD k
  have hl (i : ℕ) : weighted x y (i + 1) L = stepD ((i : R) + 1) * x * total x y i := by
    simpa only [L, total, mul_one] using (left_step x y i (fun _ _ => 1)).symm
  have hr (i : ℕ) : weighted x y (i + 1) H = stepD ((i : R) + 1) * y * total x y i := by
    simpa only [H, total, mul_one] using (right_step x y i (fun _ _ => 1)).symm
  have hxx : weighted x y (n + 2) (fun j _ => leftD j * leftD (j - 1)) =
      E * x * (D * x * total x y n) := by
    rw [← left_step x y (n + 1) (fun j _ => leftD (j - 1))]
    simp only [add_sub_cancel_right]
    exact congrArg (E * x * ·) (hl n)
  have hxy : weighted x y (n + 2) (fun j k => leftD j * rightD k) =
      E * x * (D * y * total x y n) := by
    rw [← left_step x y (n + 1) H]
    exact congrArg (E * x * ·) (hr n)
  have hyy : weighted x y (n + 2) (fun _ k => rightD k * rightD (k - 1)) =
      E * y * (D * y * total x y n) := by
    rw [← right_step x y (n + 1) (fun _ k => rightD (k - 1))]
    simp only [add_sub_cancel_right]
    exact congrArg (E * y * ·) (hr n)
  have id : ((n : R) + 1) * E * total x y (n + 2) =
      3 * (2 * (n : R) + 3) * (n + 1) * (weighted x y (n + 2) L + weighted x y (n + 2) H) -
      (weighted x y (n + 2) (fun j _ => leftD j * leftD (j - 1)) -
        2 * weighted x y (n + 2) (fun j k => leftD j * rightD k) +
        weighted x y (n + 2) (fun _ k => rightD k * rightD (k - 1))) := by
    unfold total weighted
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨j,k⟩ h
    have hn : (j : R) + k = n + 2 := by
      exact_mod_cast (show j + k = n + 2 from mem_antidiagonal.mp h)
    dsimp only [L, H, E, stepD, leftD, rightD]
    rw [Nat.cast_succ, show (n : R) = (j : R) + k - 2 by rw [hn]; ring]
    ring
  have en : ((n : R) + 1) * E ≠ 0 := by
    unfold E stepD
    have hh : (3 : R) * (((n + 1 : ℕ) : R) + 1) - 1 = 3 * (n : R) + 5 := by
      rw [Nat.cast_succ]; ring
    rw [hh]
    exact_mod_cast (show (n + 1) * ((n + 1 + 1) * (3 * n + 5) * (3 * (n + 1 + 1) + 1)) ≠ 0 by
      positivity)
  apply mul_left_cancel₀ en
  rw [id, hxx, hxy, hyy, hl (n + 1), hr (n + 1)]
  unfold E D stepD
  ring

end Sum

private abbrev Cycl := QuadraticAlgebra ℤ (-1) (-1)
private def w₁ : Cycl := ⟨19, 1⟩
private def w₂ : Cycl := ⟨18, -1⟩
private def delta : Cycl := ⟨1, 2⟩

private lemma total_cycl (n : ℕ) :
    total w₁ w₂ n = (seq 1 111 n : Cycl) + (seq 0 1 n : Cycl) * delta := by
  let _ : EuclideanDomain Cycl :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by norm_num) (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => simp [total, weighted, seq, coef, rising]
  | one =>
    rw [total, weighted, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton]
    decide
  | more n ih ih' =>
    rw [total_step, ih, ih', show w₁ + w₂ = 37 by decide, show (w₁ - w₂) ^ 2 = -3 by decide,
      seq, seq]
    push_cast; ring

private lemma sum_dvd {m d : ℕ} (hd : ∀ j k : ℕ, j + k = 4 * m → d ∣ coef j k) :
    (d : ℤ) ∣ 2 * seq 1 111 (4 * m) ∧ (d : ℤ) ∣ 2 * seq 0 1 (4 * m) := by
  have h : (d : Cycl) ∣ total w₁ w₂ (4 * m) := by
    unfold total weighted
    apply Finset.dvd_sum
    rintro ⟨j,k⟩ hjk
    obtain ⟨l, hl⟩ := hd j k (mem_antidiagonal.mp hjk)
    dsimp only
    rw [hl, Nat.cast_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  rw [total_cycl, ← Int.cast_natCast] at h
  obtain ⟨⟨r,s⟩, he⟩ := h
  have h1 := congrArg QuadraticAlgebra.re he
  have h2 := congrArg QuadraticAlgebra.im he
  simp only [delta, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, Int.cast_id] at h1 h2
  exact ⟨⟨2 * r - s, by linear_combination 2 * h1 - h2⟩, ⟨s, by linear_combination h2⟩⟩

private lemma seq_three (a b : ℤ) (n : ℕ) : (3 : ℤ) ^ (n / 2) ∣ seq a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [seq, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ']
    apply dvd_add
    · rw [show (111 : ℤ) = 3 * 37 by decide, mul_assoc (3 : ℤ)]
      exact mul_dvd_mul (dvd_mul_right _ _)
        ((pow_dvd_pow 3 (by omega : n / 2 ≤ (n + 1) / 2)).trans ih')
    · exact mul_dvd_mul (dvd_mul_right _ _) ih

private lemma scale_identity (m : ℕ) : scale m * (3 * m).factorial =
    (6 * m).factorial * m.factorial := by
  unfold scale; rw [mul_right_comm, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]

private lemma scale_pos (m : ℕ) : 0 < scale m := by
  have h := scale_identity m
  exact Nat.pos_of_mul_pos_right (h.symm ▸ (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))

private lemma scale_three (m : ℕ) : (scale m).factorization 3 ≤ 2 * m := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := congrArg (fun n : ℕ => n.factorization 3) (scale_identity m)
  simp only [Nat.factorization_mul (scale_pos m).ne' (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at h
  rw [Nat.factorization_def (3 * m).factorial Nat.prime_three,
    Nat.factorization_def (6 * m).factorial Nat.prime_three,
    Nat.factorization_def m.factorial Nat.prime_three, show 6 * m = 3 * (2 * m) by ring,
    multiplicity_factorial_mul, multiplicity_factorial_mul] at h
  by_cases hm : m = 0
  · subst m; simp [scale]
  have he := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 (by omega : 2 * m ≠ 0)
  omega

-- The shifts for multiples of d in the two progressions 3n + 2 and 3n + 4 add to d.
private def shift (d : ℕ) := if d % 3 = 1 then (d - 1) / 3 else (2 * d - 1) / 3

private lemma shift_spec {d : ℕ} (hd : 1 < d) (hc : d.Coprime 3) :
    0 < shift d ∧ shift d < d ∧ (3 * shift d + 1 = d ∨ 3 * shift d + 1 = 2 * d) := by
  have hnd : ¬ 3 ∣ d := Nat.prime_three.coprime_iff_not_dvd.mp hc.symm
  unfold shift; split <;> omega

private lemma shift_dvd {d : ℕ} (hd : 1 < d) (hc : d.Coprime 3) (n : ℕ) :
    (d ∣ 3 * n + 2 ↔ d ∣ n + shift d + 1) ∧ (d ∣ 3 * n + 4 ↔ d ∣ n + (d - shift d) + 1) := by
  obtain ⟨hr, hr', h⟩ := shift_spec hd hc
  constructor
  · rw [← hc.dvd_mul_left (n := n + shift d + 1)]
    have he : d ∣ 3 * shift d + 1 := by
      rcases h with e | e <;> rw [e]; simp
    rw [Nat.dvd_add_iff_left he (m := 3 * n + 2),
      show 3 * n + 2 + (3 * shift d + 1) = 3 * (n + shift d + 1) by omega]
  · rw [← hc.dvd_mul_left (n := n + (d - shift d) + 1)]
    have he : d ∣ 3 * (d - shift d) - 1 := by
      rcases h with e | e
      · exact ⟨2, by omega⟩
      · exact ⟨1, by omega⟩
    rw [Nat.dvd_add_iff_left he (m := 3 * n + 4),
      show 3 * n + 4 + (3 * (d - shift d) - 1) = 3 * (n + (d - shift d) + 1) by omega]

private lemma rising_count {e p b : ℕ} (n : ℕ) (hp : p.Prime) (he : 0 < e)
    (hbound : 3 * n + e < p ^ b) (s : ℕ → ℕ)
    (hs : ∀ i ∈ Ico 1 b, s (p ^ i) < p ^ i)
    (hh : ∀ i ∈ Ico 1 b, ∀ l, p ^ i ∣ 3 * l + e ↔ p ^ i ∣ l + s (p ^ i) + 1) :
    (rising e n).factorization p = ∑ i ∈ Ico 1 b, (n + s (p ^ i)) / p ^ i := by
  induction n with
  | zero =>
    rw [rising, Nat.factorization_one, Finsupp.zero_apply]
    exact (sum_eq_zero (fun i hi => by rw [zero_add, Nat.div_eq_of_lt (hs i hi)])).symm
  | succ n ih =>
    rw [rising, Nat.factorization_mul (by omega) (rising_pos he _).ne', Finsupp.add_apply,
      ih (by omega), Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega)
        (by omega : 3 * n + e < p ^ b),
      card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [show n + 1 + s (p ^ i) = n + s (p ^ i) + 1 by omega, Nat.succ_div, add_comm]
    simp only [hh i hi]

-- The extra carry in the factorial ratio requires a residue in the upper third.
private lemma div_scale_bound {m d : ℕ} (hd : 1 < d) :
    6 * m / d + m / d ≤ 3 * m / d + 4 * m / d + (if 2 * d ≤ 3 * ((4 * m)%d) then 1 else 0) := by
  have hm : (3 * m)%d ≤ 3 * (m%d) := by
    have he : (3 * m)%d = (3 * (m%d))%d := by rw [Nat.mul_mod, Nat.mul_mod 3 (m%d), Nat.mod_mod]
    rw [he]; exact Nat.mod_le _ _
  have h := Nat.add_div (a := 3 * m) (b := 3 * m) (show 0 < d by omega)
  have h' := Nat.add_div (a := 3 * m) (b := m) (show 0 < d by omega)
  rw [show 3 * m + 3 * m = 6 * m by omega] at h
  rw [show 3 * m + m = 4 * m by omega] at h'
  by_cases hc : 3 * m%d + m%d < d
  · have hm' := Nat.add_mod_of_add_mod_lt hc
    rw [show 3 * m + m = 4 * m by omega] at hm'
    split_ifs at * <;> omega
  · split_ifs at * <;> omega

private lemma div_shift_bound {d j k : ℕ} (hd : 1 < d) (hc : d.Coprime 3) :
    let r := shift d
    let s := d - r
    let n := j + k
    j / d + k / d + (j + r) / d + (k + s) / d + (if 2 * d ≤ 3 * (n%d) then 1 else 0) ≤
      (n + r) / d + (n + s) / d := by
  dsimp only
  obtain ⟨hr, hr', hr3⟩ := shift_spec hd hc
  have hs : d - shift d < d := by omega
  have h0 : 0 < d := by omega
  have he (x y : ℕ) (hy : y < d) : (x + y) / d = x / d + if d ≤ x%d + y then 1 else 0 := by
    rw [Nat.add_div h0, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hy, add_zero]
  rw [he j _ hr', he k _ hs, he (j + k) _ hr', he (j + k) _ hs, Nat.add_div h0]
  by_cases h : j % d + k % d < d
  · rw [Nat.add_mod_of_add_mod_lt h]
    split_ifs <;> omega
  · split_ifs <;> omega

private lemma coef_factorization {m j k p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h : j + k = 4 * m) :
    (scale m).factorization p ≤ (coef j k).factorization p := by
  let b := 12 * m + 5
  have hb : 12 * m + 4 < p ^ b := lt_trans (by unfold b; omega) (Nat.lt_pow_self hp.one_lt)
  let _ : Fact p.Prime := ⟨hp⟩
  have hd (i) (hi : i ∈ Ico 1 b) : 1 < p ^ i := one_lt_pow₀ hp.one_lt (by simp at hi; omega)
  have hc (i) : Nat.Coprime (p ^ i) 3 :=
    ((Nat.coprime_primes hp Nat.prime_three).mpr hp3).pow_left i
  have ha (l : ℕ) (hl : l ≤ 6 * m) :
      l.factorial.factorization p = ∑ i ∈ Ico 1 b, l / p ^ i := by
    rw [Nat.factorization_def _ hp]
    apply multiplicity_factorial
    rcases eq_or_ne l 0 with rfl | hne
    · simp [b]
    exact Nat.log_lt_of_lt_pow hne (by omega)
  have h2 (l : ℕ) (hl : l ≤ 4 * m) : (rising 2 l).factorization p =
      ∑ i ∈ Ico 1 b, (l + shift (p ^ i)) / p ^ i :=
    rising_count l hp (by decide) (by omega) shift
      (fun i hi => (shift_spec (hd i hi) (hc i)).2.1)
      (fun i hi t => (shift_dvd (hd i hi) (hc i) t).1)
  have h4 (l : ℕ) (hl : l ≤ 4 * m) : (rising 4 l).factorization p =
      ∑ i ∈ Ico 1 b, (l + (p ^ i - shift (p ^ i))) / p ^ i :=
    rising_count l hp (by decide) (by omega) (fun d => d - shift d)
      (fun i hi => by have := (shift_spec (hd i hi) (hc i)).1; have := hd i hi; omega)
      (fun i hi t => (shift_dvd (hd i hi) (hc i) t).2)
  have htop : 0 < top (j + k) := mul_pos (mul_pos (Nat.factorial_pos _)
    (rising_pos (by decide) _)) (rising_pos (by decide) _)
  have hco : coef j k ≠ 0 := by
    intro he; have ht := coef_spec j k; rw [he, zero_mul] at ht; omega
  have hi := congrArg (fun t : ℕ => t.factorization p) (scale_identity m)
  have hj := congrArg (fun t : ℕ => t.factorization p) (coef_spec j k)
  simp only [Nat.factorization_mul (scale_pos m).ne' (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hi
  simp only [Nat.factorization_mul hco (denom_pos j k).ne', Finsupp.add_apply] at hj
  suffices hh : (6 * m).factorial.factorization p + m.factorial.factorization p +
      (denom j k).factorization p ≤ (3 * m).factorial.factorization p +
        (top (j + k)).factorization p by
    omega
  unfold denom top
  have hr2 (l) : 0 < rising 2 l := rising_pos (by decide) _
  have hr4 (l) : 0 < rising 4 l := rising_pos (by decide) _
  simp (disch := simp [Nat.factorial_ne_zero, (hr2 _).ne', (hr4 _).ne']) only
    [Nat.factorization_mul, Finsupp.add_apply]
  rw [ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega), ha _ (by omega),
    ha _ (by omega), h2 _ (by omega), h2 _ (by omega), h4 _ (by omega), h4 _ (by omega)]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hu := div_scale_bound (m := m) (hd i hi)
  have hv := div_shift_bound (j := j) (k := k) (hd i hi) (hc i)
  dsimp only at hv
  rw [h] at hv ⊢
  omega

private theorem seq_scale (m : ℕ) :
    (scale m : ℤ) ∣ 2 * seq 1 111 (4 * m) ∧ (scale m : ℤ) ∣ 2 * seq 0 1 (4 * m) := by
  have h (p k : ℕ) (hp : p.Prime) (hd : p ^ k ∣ scale m) :
      ((p ^ k : ℕ) : ℤ) ∣ 2 * seq 1 111 (4 * m) ∧ ((p ^ k : ℕ) : ℤ) ∣ 2 * seq 0 1 (4 * m) := by
    have hk := (hp.pow_dvd_iff_le_factorization (scale_pos m).ne').mp hd
    by_cases hp3 : p = 3
    · subst p
      have hl := hk.trans (scale_three m)
      have aux (a b : ℤ) : ((3 ^ k : ℕ) : ℤ) ∣ 2 * seq a b (4 * m) := by
        rw [Nat.cast_pow]
        exact dvd_mul_of_dvd_right ((pow_dvd_pow (3 : ℤ) (show k ≤ 4 * m / 2 by omega)).trans
          (seq_three a b _)) _
      exact ⟨aux _ _, aux _ _⟩
    apply sum_dvd
    intro j l hsum
    have hpos : coef j l ≠ 0 := by
      have he := coef_spec j l
      have ht : 0 < top (j + l) := mul_pos (mul_pos (Nat.factorial_pos _)
        (rising_pos (by decide) _)) (rising_pos (by decide) _)
      intro hz; rw [hz, zero_mul] at he; omega
    exact (hp.pow_dvd_iff_le_factorization hpos).mpr (hk.trans (coef_factorization hp hp3 hsum))
  constructor
  · rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hk => Int.natCast_dvd.mp (h p k hp hk).1
  · rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hk => Int.natCast_dvd.mp (h p k hp hk).2

open Real

private noncomputable def remTerm : ℕ → ℝ → ℝ
  | 0 => fun x => sin (x / 3)
  | 1 => fun x => 3 * cos x * sin (x / 3) - sin x * cos (x / 3)
  | n + 2 => fun x => 3 * (2 * (n : ℝ) + 3) * cos x * remTerm (n + 1) x +
      (9 * ((n : ℝ) + 1) ^ 2 - 1) * sin x ^ 2 * remTerm n x

private noncomputable def remDeriv : ℕ → ℝ → ℝ
  | 0 => fun x => cos (x / 3) / 3
  | n + 1 => fun x => -(9 * ((n : ℝ) + 1) ^ 2 - 1) / 3 * sin x * remTerm n x

private theorem rem_deriv_relation (n : ℕ) (x : ℝ) :
    remTerm (n + 1) x = 3 * (2 * (n : ℝ) + 1) * cos x * remTerm n x -
      3 * sin x * remDeriv n x := by
  cases n <;> simp only [remTerm, remDeriv, Nat.cast_succ, Nat.cast_zero] <;> ring

private theorem rem_deriv (n : ℕ) (x : ℝ) : HasDerivAt (remTerm n) (remDeriv n x) x := by
  have hs := Real.hasDerivAt_sin x
  have hc := Real.hasDerivAt_cos x
  have hs3 := ((hasDerivAt_id' x).div_const 3).sin
  have hc3 := ((hasDerivAt_id' x).div_const 3).cos
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [remTerm, remDeriv]
    convert hs3 using 1; ring
  | one =>
    rw [remTerm, remDeriv]
    convert ((hc.const_mul 3).mul hs3).sub (hs.mul hc3) using 1
    simp only [remTerm, Nat.cast_zero]; ring
  | more n ih ih' =>
    rw [remTerm, remDeriv]
    convert ((hc.const_mul (3 * (2 * (n : ℝ) + 3))).mul ih').add
      (((hs.pow 2).const_mul (9 * ((n : ℝ) + 1) ^ 2 - 1)).mul ih) using 1
    rw [remDeriv, Nat.cast_succ, Pi.pow_apply]
    linear_combination -(9 * ((n : ℝ) + 1) ^ 2 - 1) / 3 * sin x * rem_deriv_relation n x

private theorem rem_zero (n : ℕ) : remTerm n 0 = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [remTerm]
  | one => simp [remTerm]
  | more n ih ih' => simp [remTerm, ih']

private theorem rem_sign (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < π / 2) :
    0 < (-1 : ℝ) ^ n * remTerm n x := by
  induction n generalizing x with
  | zero =>
    rw [remTerm, pow_zero, one_mul]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  | succ n ih =>
    obtain ⟨y, ⟨hy, hy'⟩, he⟩ := exists_hasDerivAt_eq_slope (remTerm (n + 1))
      (remDeriv (n + 1)) hx (fun x _ => (rem_deriv _ x).continuousAt.continuousWithinAt)
      (fun x _ => rem_deriv _ x)
    rw [rem_zero, sub_zero, sub_zero, eq_div_iff hx.ne', remDeriv] at he
    have hp : 0 < 9 * ((n : ℝ) + 1) ^ 2 - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hys : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
    rw [← he, pow_succ, show (-1 : ℝ) ^ n * -1 *
        (-(9 * ((n : ℝ) + 1) ^ 2 - 1) / 3 * sin y * remTerm n y * x) =
          ((9 * ((n : ℝ) + 1) ^ 2 - 1) / 3 * sin y * x) * ((-1) ^ n * remTerm n y) by ring]
    exact mul_pos (by positivity) (ih hy (by linarith))

private theorem rem_scaled {x d s : ℝ} (h1 : d * cos x = 37) (h2 : d * sin x = s)
    (hs : s ^ 2 = 3) (n : ℕ) :
    d ^ n * remTerm n x = seq 1 111 n * sin (x / 3) - seq 0 1 n * s * cos (x / 3) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq, remTerm]
  | one =>
    simp only [seq, remTerm, Int.cast_ofNat, Int.cast_one, pow_one]
    linear_combination 3 * sin (x / 3) * h1 - cos (x / 3) * h2
  | more n ih ih' =>
    have hsq : d ^ 2 * sin x ^ 2 = 3 := by rw [← mul_pow, h2, hs]
    rw [remTerm, seq, seq]
    push_cast
    have he : d ^ (n + 2) * (3 * (2 * (n : ℝ) + 3) * cos x * remTerm (n + 1) x +
        (9 * ((n : ℝ) + 1) ^ 2 - 1) * sin x ^ 2 * remTerm n x) =
        3 * (2 * (n : ℝ) + 3) * (d * cos x) * (d ^ (n + 1) * remTerm (n + 1) x) +
        (9 * ((n : ℝ) + 1) ^ 2 - 1) * (d ^ 2 * sin x ^ 2) * (d ^ n * remTerm n x) := by ring
    rw [he, h1, hsq, ih, ih']; ring

private theorem seq_root : ∃ z : ℝ, (0 < z ∧ z < 1 / 100 ∧
    111 * z - 111 * z ^ 3 - 1 + 9 * z ^ 2 = 0) ∧
    ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * (seq 1 111 n * z - seq 0 1 n) := by
  let s : ℝ := √3
  let x := arctan (s / 37)
  let d := 37 / cos x
  have hs : s ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs0 : 0 < s := sqrt_pos.mpr (by norm_num)
  have hx : 0 < x := arctan_pos.mpr (by positivity)
  have hx' : x < π / 2 := arctan_lt_pi_div_two _
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩
  have hc3 : 0 < cos (x / 3) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hd : 0 < d := by unfold d; positivity
  have ht : 37 * sin x = s * cos x := by
    have h0 : tan x = s / 37 := tan_arctan _
    rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' (by norm_num : (37 : ℝ) ≠ 0)] at h0
    linarith
  have h1 : d * cos x = 37 := div_mul_cancel₀ _ hc.ne'
  have h2 : d * sin x = s := by
    apply mul_right_cancel₀ hc.ne'
    linear_combination sin x * h1 + ht
  let z := sin (x / 3) / (s * cos (x / 3))
  have hpos := mul_pos hs0 hc3
  have hz : z * (s * cos (x / 3)) = sin (x / 3) := div_mul_cancel₀ _ hpos.ne'
  have sign (n : ℕ) : 0 < (-1 : ℝ) ^ n * (seq 1 111 n * z - seq 0 1 n) := by
    apply pos_of_mul_pos_left _ hpos.le
    have hp := mul_pos (pow_pos hd n) (rem_sign n hx hx')
    have he : (-1 : ℝ) ^ n * (seq 1 111 n * z - seq 0 1 n) * (s * cos (x / 3)) =
        d ^ n * ((-1 : ℝ) ^ n * remTerm n x) := by
      linear_combination (-1 : ℝ) ^ n * (seq 1 111 n : ℝ) * hz -
        (-1 : ℝ) ^ n * rem_scaled h1 h2 hs n
    exact he.symm ▸ hp
  refine ⟨z, ⟨?_, ?_, ?_⟩, sign⟩
  · simpa [seq] using sign 0
  · have hh := sign 1
    norm_num [seq] at hh; linarith
  · have he : 37 * (3 * sin (x / 3) * cos (x / 3) ^ 2 - sin (x / 3) ^ 3) =
        s * (cos (x / 3) ^ 3 - 3 * sin (x / 3) ^ 2 * cos (x / 3)) := by
      have ht' := ht
      rw [show x = 3 * (x / 3) by ring, sin_three_mul, cos_three_mul] at ht'
      linear_combination ht' + (111 * sin (x / 3) + 3 * s * cos (x / 3)) * sin_sq_add_cos_sq (x / 3)
    rw [← hz] at he
    apply mul_right_cancel₀ (show s * cos (x / 3) ^ 3 ≠ 0 by positivity)
    linear_combination he + (37 * z ^ 3 - 3 * z ^ 2) * s * cos (x / 3) ^ 3 * hs

private lemma seq_size (n : ℕ) :
    0 < (seq 1 111 n : ℝ) ∧ (seq 1 111 n : ℝ) ≤ 223 ^ n * n.factorial := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [seq]
  | one => norm_num [seq]
  | more n ih ih' =>
    rw [seq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    let a := 111 * (2 * (n : ℝ) + 3)
    let b := 3 * (9 * ((n : ℝ) + 1) ^ 2 - 1)
    have hb : 0 < b := by unfold b; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have ha : 0 < a := by unfold a; positivity
    refine ⟨add_pos (mul_pos ha ih'.1) (mul_pos hb ih.1), ?_⟩
    apply (add_le_add (mul_le_mul_of_nonneg_left ih'.2 ha.le)
      (mul_le_mul_of_nonneg_left ih.2 hb.le)).trans
    rw [Nat.factorial_succ, pow_succ, pow_succ, pow_succ]
    push_cast
    have hd : a * 223 * (n + 1) + b ≤ (223 : ℝ) ^ 2 * (n + 2) * (n + 1) := by
      unfold a b; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [mul_le_mul_of_nonneg_right hd
      (show (0 : ℝ) ≤ 223 ^ n * n.factorial by positivity)]

private def Alternates (z : ℝ) : Prop :=
  ∀ n : ℕ, 0 < (-1 : ℝ) ^ n * (seq 1 111 n * z - seq 0 1 n)

private lemma seq_error {z : ℝ} (hz : z < 1 / 100) (hs : Alternates z) (n : ℕ) :
    |seq 1 111 n * z - (seq 0 1 n : ℝ)| ≤ (61 / 500 : ℝ) ^ n * n.factorial := by
  let e (i : ℕ) := (-1 : ℝ) ^ i * (seq 1 111 i * z - seq 0 1 i)
  have hpos (i) : 0 < e i := hs i
  have hstep (i : ℕ) : e (i + 1) ≤ 61 / 500 * (i + 1) * e i := by
    let a := 111 * (2 * (i : ℝ) + 3)
    let b := 3 * (9 * ((i : ℝ) + 1) ^ 2 - 1)
    have he : e (i + 2) = b * e i - a * e (i + 1) := by
      unfold e a b
      rw [seq, seq, pow_succ, pow_succ]; push_cast; ring
    have hab : b ≤ a * (61 / 500 * (i + 1)) := by
      unfold a b; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    apply le_of_mul_le_mul_left _ (show 0 < a by unfold a; positivity)
    linarith only [he, hpos (i + 2), mul_le_mul_of_nonneg_right hab (hpos i).le]
  have habs : |seq 1 111 n * z - (seq 0 1 n : ℝ)| = e n := by
    conv_rhs => rw [← abs_of_pos (hpos n)]
    simp [e]
  rw [habs]
  clear habs
  induction n with
  | zero => simp [e, seq]; linarith [hz]
  | succ n ih =>
    refine (hstep n).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [pow_succ, Nat.factorial_succ]; push_cast; exact le_of_eq (by ring)

private theorem scale_succ (m : ℕ) : scale (m + 1) =
    8 * (6 * m + 1) * (6 * m + 3) * (6 * m + 5) * (m + 1) * scale m := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (3 * (m + 1)))
  rw [scale_identity, show 6 * (m + 1) = 6 * m + 6 by omega, show 3 * (m + 1) = 3 * m + 3 by omega]
  simp only [Nat.factorial_succ]
  have h := congrArg (fun x => 8 * (6 * m + 1) * (6 * m + 3) * (6 * m + 5) * (m + 1) *
    (3 * m + 1) * (3 * m + 2) * (3 * m + 3) * x) (scale_identity m)
  exact (by ring : _ = 8 * (6 * m + 1) * (6 * m + 3) * (6 * m + 5) * (m + 1) *
    (3 * m + 1) * (3 * m + 2) * (3 * m + 3) * ((6 * m).factorial * m.factorial)).trans
    (h.symm.trans (by ring))

private theorem scale_size (m : ℕ) :
    (13 / 2 : ℝ) ^ m * (4 * m).factorial ≤ 2 * scale m := by
  induction m with
  | zero => norm_num [scale]
  | succ m ih =>
    cases m with
    | zero => norm_num [scale, Nat.factorial]
    | succ m =>
      let k := m + 1
      have hh : (13 / 2 : ℝ) * ((4 * k + 4 : ℕ) * ((4 * k + 3 : ℕ) *
          ((4 * k + 2 : ℕ) * (4 * k + 1 : ℕ)))) ≤
          8 * (6 * (k : ℝ) + 1) * (6 * k + 3) * (6 * k + 5) * (k + 1) := by
        unfold k; push_cast
        have hn : (0 : ℝ) ≤ m := by positivity
        ring_nf
        linarith [pow_nonneg hn 2, pow_nonneg hn 3, pow_nonneg hn 4]
      change (13 / 2 : ℝ) ^ (k + 1) * (4 * (k + 1)).factorial ≤ 2 * scale (k + 1)
      rw [scale_succ, pow_succ, show 4 * (k + 1) = 4 * k + 4 by omega]
      simp only [Nat.factorial_succ]
      push_cast at hh ⊢
      change (13 / 2 : ℝ) ^ k * (4 * k).factorial ≤ 2 * scale k at ih
      have h1 := mul_le_mul_of_nonneg_right hh
        (show (0 : ℝ) ≤ (13 / 2) ^ k * (4 * k).factorial by positivity)
      have h2 := mul_le_mul_of_nonneg_left ih
        (show (0 : ℝ) ≤ 8 * (6 * (k : ℝ) + 1) * (6 * k + 3) * (6 * k + 5) * (k + 1) by positivity)
      linarith only [h1, h2]

private theorem normalized_bounds {z : ℝ} (hz : z < 1 / 100) (hs : Alternates z) (m : ℕ) :
    (seq 1 111 (4 * m) : ℝ) ≤ 2 * scale m * (400000000 : ℝ) ^ m ∧
    |seq 1 111 (4 * m) * z - (seq 0 1 (4 * m) : ℝ)| * 27000 ^ m ≤ 2 * scale m := by
  constructor
  · refine (seq_size _).2.trans ?_
    rw [pow_mul]
    have h := pow_le_pow_left₀ (by norm_num) (by norm_num : (223 : ℝ) ^ 4 ≤ 13 / 2 * 400000000) m
    rw [mul_pow] at h
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (scale_size m) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (seq_error hz hs _) (by positivity)).trans ?_
    rw [pow_mul, mul_right_comm, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      (by positivity)).trans (scale_size m)

private theorem det_vanish {z : ℝ} (hz : z < 1 / 100) (hs : Alternates z) (m : ℕ)
    {p q : ℤ} (hq : (0 : ℝ) < q) (hlo : 320 * (400000000 : ℝ) ^ m ≤ (q : ℝ) ^ 2)
    (hhi : 8 * (q : ℝ) < 27000 ^ m) (hp : |(p : ℝ) - q * z| * (q : ℝ) ^ 2 ≤ 40) :
    seq 1 111 (4 * m) * p - seq 0 1 (4 * m) * q = 0 := by
  let X := seq 1 111 (4 * m)
  let Y := seq 0 1 (4 * m)
  let M : ℝ := scale m
  have hx : (0 : ℝ) < X := (seq_size _).1
  have hm : 0 < M := by
    have h := scale_size m
    have hf : (0 : ℝ) < (13 / 2) ^ m * (4 * m).factorial := by positivity
    unfold M; linarith
  obtain ⟨ha, hb⟩ := normalized_bounds hz hs m
  change (X : ℝ) ≤ 2 * M * 400000000 ^ m at ha
  change |(X : ℝ) * z - Y| * 27000 ^ m ≤ 2 * M at hb
  have h1 : |(X : ℝ) * (p - q * z)| ≤ M / 4 := by
    rw [abs_mul, abs_of_pos hx]
    apply le_of_mul_le_mul_right _ (show 0 < (q : ℝ) ^ 2 by positivity)
    linarith only [ha, mul_le_mul_of_nonneg_left hp hx.le, mul_le_mul_of_nonneg_left hlo hm.le]
  have h2 : |(X * z - Y) * (q : ℝ)| < M / 4 := by
    rw [abs_mul, abs_of_pos hq]
    apply lt_of_mul_lt_mul_right _ (show (0 : ℝ) ≤ 27000 ^ m by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb hq.le, mul_lt_mul_of_pos_left hhi hm]
  have h3 : |2 * (X : ℝ) * p - 2 * Y * q| < M := by
    rw [abs_le] at h1; rw [abs_lt] at h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  unfold M at h3
  have h4 : |2 * X * p - 2 * Y * q| < (scale m : ℤ) := by exact_mod_cast h3
  have hdiv : (scale m : ℤ) ∣ 2 * X * p - 2 * Y * q :=
    dvd_sub (dvd_mul_of_dvd_left (seq_scale m).1 _) (dvd_mul_of_dvd_left (seq_scale m).2 _)
  by_contra he
  have hne : 2 * X * p - 2 * Y * q ≠ 0 := fun h => he (by
    change X * p - Y * q = 0
    linarith)
  have h5 : (scale m : ℤ) ≤ |2 * X * p - 2 * Y * q| := by
    apply Int.le_of_dvd (abs_pos.mpr hne)
    rcases le_or_gt 0 (2 * X * p - 2 * Y * q) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg h, dvd_neg]
  omega

private theorem det_separate {p q : ℤ} (hq : 0 < q) (n : ℕ)
    (h : seq 1 111 n * p - seq 0 1 n * q = 0)
    (h' : seq 1 111 (n + 4) * p - seq 0 1 (n + 4) * q = 0) : False := by
  let d (i : ℕ) := seq 1 111 i * p - seq 0 1 i * q
  let a (i : ℕ) := 111 * (2 * (i : ℤ) + 3)
  let b (i : ℕ) := 3 * (9 * ((i : ℤ) + 1) ^ 2 - 1)
  have ha (i) : 0 < a i := by unfold a; positivity
  have hb (i) : 0 < b i := by unfold b; nlinarith [Nat.cast_nonneg (α := ℤ) i]
  have step (i) : d (i + 2) = a i * d (i + 1) + b i * d i := by
    unfold d a b; rw [seq, seq]; ring
  have nz (i) : d i = 0 → d (i + 1) ≠ 0 := by
    induction i with
    | zero => simp only [d, seq]; omega
    | succ i ih =>
      intro h1 h2
      rw [step, h1, mul_zero, zero_add] at h2
      exact ih ((mul_eq_zero.mp h2).resolve_left (hb i).ne') h1
  change d n = 0 at h
  change d (n + 4) = 0 at h'
  have hh : d (n + 2) = a n * d (n + 1) := by rw [step, h]; ring
  have he : (a (n + 2) * (a (n + 1) * a n + b (n + 1)) + b (n + 2) * a n) * d (n + 1) = 0 := by
    rw [step (n + 2), step (n + 1), hh] at h'
    linear_combination h'
  exact nz n h ((mul_eq_zero.mp he).resolve_left (ne_of_gt
    (add_pos (mul_pos (ha _) (add_pos (mul_pos (ha _) (ha _)) (hb _))) (mul_pos (hb _) (ha _)))))

private theorem power_compare {m : ℕ} (hm : 90 ≤ m) :
    20480 * (400000000 : ℝ) ^ (m + 2) ≤ (27000 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ _ (m + 2), pow_succ _ m, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 400000000 by norm_num),
      show (0 : ℝ) ≤ (27000 ^ m) ^ 2 from sq_nonneg _]

public theorem cubic_approximation : ∃ z : ℝ,
    (0 < z ∧ z < 1 / 100 ∧ 111 * z - 111 * z ^ 3 - 1 + 9 * z ^ 2 = 0) ∧
    ∀ p q : ℤ, (10 : ℤ) ^ 410 < q →
    40 < |(p : ℝ) - q * z| * (q : ℝ) ^ 2 := by
  obtain ⟨z, hz, hs⟩ := seq_root
  refine ⟨z, hz, ?_⟩
  intro p q hq
  by_contra! hbad
  have hq' : (27000 : ℝ) ^ 90 < q := by
    exact_mod_cast (lt_of_le_of_lt (by decide +kernel : (27000 : ℤ) ^ 90 ≤ 10 ^ 410) hq)
  have hlarge : (27000 : ℝ) ^ 90 ≤ 8 * q := by linarith only [hq']
  have hpos : (0 : ℝ) < q := by linarith only [hlarge]
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 8 * q by linarith only [hlarge])
    (show (1 : ℝ) < 27000 by norm_num)
  have hm90 : 90 ≤ m := by
    by_contra! hm90
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num) hm90).trans hlarge)) hm'
  have hlo : 320 * (400000000 : ℝ) ^ (m + 2) ≤ (q : ℝ) ^ 2 := by
    linarith only [power_compare hm90, pow_le_pow_left₀ (by positivity) hm 2]
  have hlo' : 320 * (400000000 : ℝ) ^ (m + 1) ≤ (q : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : m + 1 ≤ m + 2))
      (by norm_num)).trans hlo
  have hhi := hm'.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : m + 1 ≤ m + 2))
  apply det_separate (p := p) (q := q) (by exact_mod_cast hpos) _
    (det_vanish hz.2.1 hs (m + 1) hpos hlo' hm' hbad)
  rw [show 4 * (m + 1) + 4 = 4 * (m + 2) by omega]
  exact det_vanish hz.2.1 hs (m + 2) hpos hlo hhi hbad

end MetaMathlibExt.NagellLjunggren
