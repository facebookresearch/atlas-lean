/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Costs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large square divisors in an interval

The count for each prime square is bounded by the interval length divided by the square,
plus one for rounding. Primes greater than three lie in two residue classes modulo six.
Within each class the reciprocal squares have a telescoping bound, and the upper cutoff
controls how many rounding terms occur.
-/

namespace Nat.SquareInterval

open Finset

/-- Splitting the count of multiples in `(0,v]` at `u`. -/
private theorem card_multiples_Ioc_add {u v : ℕ} (huv : u ≤ v) (d : ℕ) :
    #{m ∈ Ioc u v | d ∣ m} + u / d = v / d := by
  have hdisj : Disjoint (Ioc 0 u) (Ioc u v) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [← Nat.Ioc_filter_dvd_card_eq_div u d, ← Nat.Ioc_filter_dvd_card_eq_div v d,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le u) huv, filter_union,
    card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)), add_comm]

/-- The number of multiples of `d` in a real interval of length `h` is at most `h/d + 1`. -/
private theorem card_multiples_real_le {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (d : ℕ) :
    (#{m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊ | d ∣ m} : ℝ) ≤ h / d + 1 := by
  have hab : a ≤ a + h := le_add_of_nonneg_right hh
  have hcount := card_multiples_Ioc_add (Nat.floor_le_floor hab) d
  rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast] at hcount
  have hcountReal :
      (#{m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊ | d ∣ m} : ℝ) + ↑⌊a / (d : ℝ)⌋₊ =
        (⌊(a + h) / (d : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast hcount
  have htop : (⌊(a + h) / (d : ℝ)⌋₊ : ℝ) ≤ a / d + h / d := by
    calc
      _ ≤ (a + h) / (d : ℝ) := Nat.floor_le (by positivity)
      _ = _ := add_div _ _ _
  have hbottom := Nat.lt_floor_add_one (a / (d : ℝ))
  linarith only [hcountReal, htop, hbottom]

/-- Every prime greater than three has remainder one or five modulo six. -/
private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ : ¬ 2 ∣ p := fun hd => by
    have := (hp.dvd_iff_eq (by decide)).mp hd
    omega
  have h₃ : ¬ 3 ∣ p := fun hd => by
    have := (hp.dvd_iff_eq (by decide)).mp hd
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at h₂ h₃
  omega

/-- A finite subset of a residue class has at most `x/6 + 1` elements up to `x`. -/
private theorem card_le_of_mod (S : Finset ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hr : ∀ p ∈ S, p % 6 = r) (hS : ∀ p ∈ S, (p : ℝ) ≤ x) :
    (S.card : ℝ) ≤ x / 6 + 1 := by
  have hcard : S.card ≤ (range (⌊x / 6⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p / 6)
    · intro p hp
      have hp' := hS p (mem_coe.mp hp)
      have hmulNat : (p / 6) * 6 ≤ p := by omega
      have hmul : ((p / 6 : ℕ) : ℝ) * 6 ≤ p := by exact_mod_cast hmulNat
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor ((le_div_iff₀ (by norm_num)).mpr (hmul.trans hp')))))
    · intro p hp q hq hpq
      have hp' := hr p (mem_coe.mp hp)
      have hq' := hr q (mem_coe.mp hq)
      change p / 6 = q / 6 at hpq
      omega
  rw [card_range] at hcard
  have hcast : (S.card : ℝ) ≤ (⌊x / 6⌋₊ : ℕ) + 1 := by exact_mod_cast hcard
  have hfloor : (⌊x / 6⌋₊ : ℝ) ≤ x / 6 := Nat.floor_le (by positivity)
  linarith only [hcast, hfloor]

/-- The reciprocal square at `p` is bounded by the difference of two successive
reciprocals spaced six apart, divided by six. -/
private theorem inv_sq_telescoping {x : ℝ} (hx : 3 < x) :
    1 / x ^ 2 + 1 / (6 * (x + 3)) ≤ 1 / (6 * (x - 3)) := by
  have hm : 0 < x - 3 := by linarith
  have hp : 0 < x + 3 := by linarith
  have hdenom : (x - 3) * (x + 3) ≤ x ^ 2 := by nlinarith
  calc
    _ ≤ 1 / ((x - 3) * (x + 3)) + 1 / (6 * (x + 3)) :=
      _root_.add_le_add (one_div_le_one_div_of_le (mul_pos hm hp) hdenom) le_rfl
    _ = _ := by
      field_simp [ne_of_gt hm, ne_of_gt hp]
      ring

/-- Sum the reciprocal-square bound in one residue class by inserting successive minima. -/
private theorem sum_inv_sq_le_of_mod (S : Finset ℕ) (r : ℕ) :
    ∀ {b : ℝ}, 0 < b → (∀ p ∈ S, p % 6 = r ∧ b ≤ (p : ℝ) - 3) →
      (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 / (6 * b) := by
  induction S using Finset.induction_on_min with
  | empty =>
      intro b hb _
      rw [sum_empty]
      positivity
  | insert p S hmin ih =>
      intro b hb hS
      obtain ⟨hpmod, hpbound⟩ := hS p (mem_insert_self _ _)
      have hp : (3 : ℝ) < p := by linarith
      have htail := ih (b := (p : ℝ) + 3) (by linarith) (by
        intro q hq
        have hqmod := (hS q (mem_insert_of_mem hq)).1
        have hpq := hmin q hq
        have hgap : p + 6 ≤ q := by omega
        have hgapReal : (p : ℝ) + 6 ≤ q := by exact_mod_cast hgap
        exact ⟨hqmod, by linarith⟩)
      have hnot : p ∉ S := fun hpS => (lt_irrefl p) (hmin p hpS)
      rw [sum_insert hnot]
      calc
        _ ≤ 1 / (p : ℝ) ^ 2 + 1 / (6 * ((p : ℝ) + 3)) := _root_.add_le_add le_rfl htail
        _ ≤ 1 / (6 * ((p : ℝ) - 3)) := inv_sq_telescoping hp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hpbound (by norm_num))

/-- A lower bound for the exponential at a base point supplies a linear bound to its right. -/
private theorem exp_lower_tangent {x y M : ℝ} (hxy : x ≤ y) (hM : M ≤ Real.exp x) :
    M * (1 + (y - x)) ≤ Real.exp y := by
  calc
    _ ≤ Real.exp x * (1 + (y - x)) := mul_le_mul_of_nonneg_right hM (by linarith)
    _ ≤ Real.exp x * Real.exp (y - x) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (y - x))
        (Real.exp_nonneg x)
    _ = _ := by rw [← Real.exp_add, show x + (y - x) = y by ring]

/-- The lower prime cutoff leaves at least `2.19 * L` after subtracting three. -/
private theorem lower_cutoff_le_prime_sub_three {L : ℝ} {p : ℕ} (hp : 89 ≤ p)
    (hlog : 0.115 * L ≤ Real.log p) : 2.19 * L ≤ (p : ℝ) - 3 := by
  have hpReal : (89 : ℝ) ≤ p := by exact_mod_cast hp
  by_cases hL : L ≤ 39
  · linarith only [hL, hpReal]
  · have hbase : (88.6 : ℝ) ≤ Real.exp 4.485 :=
      le_trans (by norm_num) (Real.sum_le_exp_of_nonneg (x := 4.485) (by norm_num) 13)
    have htan := exp_lower_tangent (y := 0.115 * L) (by linarith only [hL]) hbase
    have hexp := (Real.le_log_iff_exp_le (show (0 : ℝ) < p by linarith)).mp hlog
    linarith only [hL, htan, hexp]

/-- The total rounding allowance for both residue classes is at most `0.0345 * exp L`. -/
private theorem rounding_bound {L : ℝ} (hL : 37 ≤ L) :
    L * (Real.exp (0.84 * L) / 3 + 2) ≤ 0.0345 * Real.exp L := by
  have hbase : (365 : ℝ) ≤ Real.exp 5.92 :=
    le_trans (by norm_num) (Real.sum_le_exp_of_nonneg (x := 5.92) (by norm_num) 12)
  have hbase' : (500000 : ℝ) ≤ Real.exp 37 :=
    le_trans (by norm_num) (Real.pow_div_factorial_le_exp (x := 37) (by norm_num) 5)
  have hcut : L ≤ (37 / 365) * Real.exp (0.16 * L) := by
    have ht := exp_lower_tangent (y := 0.16 * L) (by linarith only [hL]) hbase
    linarith only [hL, ht]
  have hlength : L ≤ (37 / 500000) * Real.exp L := by
    have ht := exp_lower_tangent (y := L) hL hbase'
    linarith only [hL, ht]
  have hcut' : L * Real.exp (0.84 * L) ≤ (37 / 365) * Real.exp L := by
    calc
      _ ≤ ((37 / 365) * Real.exp (0.16 * L)) * Real.exp (0.84 * L) :=
        mul_le_mul_of_nonneg_right hcut (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show 0.16 * L + 0.84 * L = L by ring]
  nlinarith only [hcut', hlength, Real.exp_nonneg L]

/-- Let `a ≥ 0`, `h > 1` and `L = log h ≥ 37`. For a finite set `P` of primes `p ≥ 89`
with `0.115 L ≤ log p < 0.84 L`, sum over `p ∈ P` the number of multiples of `p²` in
`(a, a + h]`. Multiplying this sum by `L` gives at most `0.19 h`. -/
public theorem squares_bound {a h L : ℝ} (ha : 0 ≤ a) (hh : 1 < h) (hl : L = Real.log h)
    (hlarge : 37 ≤ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 89 ≤ p ∧ 0.115 * L ≤ Real.log p ∧ Real.log p < 0.84 * L) :
    L * (∑ p ∈ P, (#{m ∈ Finset.Ioc ⌊a⌋₊ ⌊a + h⌋₊ | p ^ 2 ∣ m} : ℝ)) ≤ 0.19 * h := by
  have hhpos : 0 < h := by linarith
  have hLpos : 0 < L := by linarith
  let hits (p : ℕ) : ℝ := #{m ∈ Ioc ⌊a⌋₊ ⌊a + h⌋₊ | p ^ 2 ∣ m}
  have hclass (S : Finset ℕ) (r : ℕ) (hsub : S ⊆ P) (hr : ∀ p ∈ S, p % 6 = r) :
      L * (∑ p ∈ S, hits p) ≤ h / (6 * 2.19) + L * (Real.exp (0.84 * L) / 6 + 1) := by
    have hrecip := sum_inv_sq_le_of_mod S r (b := 2.19 * L) (by positivity) (by
      intro p hpS
      obtain ⟨_, hmin, hlog, _⟩ := hp p (hsub hpS)
      exact ⟨hr p hpS, lower_cutoff_le_prime_sub_three hmin hlog⟩)
    have hcard := card_le_of_mod S r (Real.exp_nonneg _) hr (by
      intro p hpS
      obtain ⟨hprime, _, _, hlog⟩ := hp p (hsub hpS)
      have hpReal : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      exact ((Real.log_lt_iff_lt_exp hpReal).mp hlog).le)
    calc
      _ ≤ L * (∑ p ∈ S, (h * (1 / (p : ℝ) ^ 2) + 1)) := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) hLpos.le
        have hcount := card_multiples_real_le ha hhpos.le (p ^ 2)
        have hcast : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ 2 := Nat.cast_pow p 2
        rw [hcast] at hcount
        simpa only [hits, div_eq_mul_inv, one_mul] using hcount
      _ = L * (h * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + (S.card : ℝ)) := by
        rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ L * (h * (1 / (6 * (2.19 * L))) + (Real.exp (0.84 * L) / 6 + 1)) :=
        mul_le_mul_of_nonneg_left
          (_root_.add_le_add (mul_le_mul_of_nonneg_left hrecip hhpos.le) hcard) hLpos.le
      _ = _ := by field_simp [ne_of_gt hLpos]
  have h₁ := hclass (P.filter fun p => p % 6 = 1) 1 (filter_subset _ _)
    (fun _ hp₁ => (mem_filter.mp hp₁).2)
  have h₅ := hclass (P.filter fun p => ¬ p % 6 = 1) 5 (filter_subset _ _) (by
    intro p hp₅
    obtain ⟨hpP, hne⟩ := mem_filter.mp hp₅
    obtain ⟨hprime, hmin, _⟩ := hp p hpP
    exact (prime_mod_six hprime (by omega)).resolve_left hne)
  have hround := rounding_bound hlarge
  have hexp : Real.exp L = h := by rw [hl, Real.exp_log hhpos]
  rw [hexp] at hround
  change L * (∑ p ∈ P, hits p) ≤ _
  rw [← sum_filter_add_sum_filter_not P (fun p => p % 6 = 1) hits, mul_add]
  calc
    _ ≤ (h / (6 * 2.19) + L * (Real.exp (0.84 * L) / 6 + 1)) +
        (h / (6 * 2.19) + L * (Real.exp (0.84 * L) / 6 + 1)) :=
      _root_.add_le_add h₁ h₅
    _ = h / (3 * 2.19) + L * (Real.exp (0.84 * L) / 3 + 2) := by ring
    _ ≤ h / (3 * 2.19) + 0.0345 * h := _root_.add_le_add le_rfl hround
    _ = (1 / (3 * 2.19) + 0.0345) * h := by ring
    _ ≤ 0.19 * h := mul_le_mul_of_nonneg_right (by norm_num) hhpos.le

end Nat.SquareInterval
