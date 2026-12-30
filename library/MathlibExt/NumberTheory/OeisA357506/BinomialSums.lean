/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Binomial sums at two adjacent indices

Work modulo $p^5$ with $x_k=p/k$ for $1\le k<p$. Writing the two binomial sums with
products of $1-x_k$ and $1+x_k$ gives prefix recurrences. Their product introduces only
squares, so terms of degree five and above vanish. The remaining double sum is the second
elementary symmetric sum in the squares; the alternating binomial moments reduce to single
power sums by Pascal's rule. Reflection $k\mapsto p-k$ then cancels the first two power sums.
-/

namespace MathlibExt.NumberTheory.OeisA357506

open Finset

/-- Residues modulo the fifth power. -/
abbrev R (p : ℕ) := ZMod (p ^ 5)

/-- The reciprocal indexed starting at zero (index zero means denominator one). -/
abbrev u (p i : ℕ) : R p := ((i + 1 : ℕ) : R p)⁻¹

/-- The scaled reciprocal at index $i$, with denominator $i+1$. -/
abbrev x (p i : ℕ) : R p := p * u p i

/-- A prefix power sum of the scaled reciprocals. -/
def S (p m n : ℕ) : R p := ∑ i ∈ range n, x p i ^ m

/-- The modulus vanishes. -/
theorem fifth (p : ℕ) : (p : R p) ^ 5 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

/-- The reciprocal cancels its denominator below the prime. -/
theorem inv_spec {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i + 1 < p) :
    ((i + 1 : ℕ) : R p) * u p i = 1 :=
  ZMod.coe_mul_inv_eq_one _ ((Nat.coprime_of_lt_prime (by omega) hi hp).symm.pow_right 5)

/-- Two is cancellable at an odd prime. -/
theorem unit_two {p : ℕ} (hp : p.Prime) (h : 2 < p) : IsUnit (2 : R p) :=
  (ZMod.isUnit_iff_coprime 2 _).2 ((Nat.coprime_of_lt_prime (by decide) h hp).symm.pow_right 5)

/-- The power sum extended by one term. -/
theorem S_succ (p m n : ℕ) : S p m (n + 1) = S p m n + x p n ^ m :=
  sum_range_succ _ _

/-- A nonconstant power below $p-1$ sums to zero after reduction to the prime field. -/
theorem reduce_sum {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) (hm' : m < p - 1) :
    (p : R p) ∣ ∑ i ∈ range (p - 1), u p i ^ m := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  let primeNeZero : NeZero p := ⟨hp.ne_zero⟩
  let modulusNeZero : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let φ := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  let f (k : ZMod p) := k⁻¹ ^ m
  have hfin : ∑ k : ZMod p, f k = 0 := by
    calc
      _ = ∑ k : ZMod p, k ^ m := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun k => k ^ m)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using hm')
  have hnat : ∑ i ∈ range p, f i = ∑ k : ZMod p, f k := by
    refine sum_bij (fun i _ => (i : ZMod p)) (by simp) ?_ ?_ (by simp)
    · intro i hi j hj h
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
        using congrArg ZMod.val h
    · intro k _
      exact ⟨k.val, mem_range.mpr k.val_lt, ZMod.natCast_zmod_val k⟩
  have he := sum_range_succ' (fun i : ℕ => f i) (p - 1)
  rw [Nat.sub_add_cancel hp.pos] at he
  rw [he] at hnat
  have h0 : f 0 = 0 := by simp [f, hm.ne']
  simp only [Nat.cast_zero, h0, add_zero] at hnat
  let z : R p := ∑ i ∈ range (p - 1), u p i ^ m
  have hv : φ z = 0 := by
    rw [show φ z = ∑ i ∈ range (p - 1), f (i + 1 : ℕ) by
      dsimp only [z]; rw [map_sum]; apply sum_congr rfl; intro i hi
      rw [map_pow]; congr 1
      have e := congrArg φ (inv_spec hp i (by have hi_lt := mem_range.mp hi; omega))
      simp only [map_mul, map_natCast, map_one] at e
      exact eq_inv_of_mul_eq_one_right e]
    exact hnat.trans hfin
  have hval : (z.val : ZMod p) = 0 := by
    calc
      _ = φ (z.val : R p) := (map_natCast φ _).symm
      _ = 0 := by rwa [ZMod.natCast_zmod_val]
  obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  exact ⟨b, by calc z = (z.val : R p) := (ZMod.natCast_zmod_val z).symm
                    _ = _ := by rw [hb, Nat.cast_mul]⟩

private theorem S_factor (p m n : ℕ) :
    S p m n = (p : R p) ^ m * ∑ i ∈ range n, u p i ^ m := by
  simp only [S, x, mul_pow, mul_sum]

/-- The scaled square sum gains a third power of the prime. -/
theorem square_div {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) :
    (p : R p) ^ 3 ∣ S p 2 (p - 1) := by
  obtain ⟨b, hb⟩ := reduce_sum hp (m := 2) (by decide) (by omega : 2 < p - 1)
  exact ⟨b, by rw [S_factor, hb]; ring⟩

private theorem S_four {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) : S p 4 (p - 1) = 0 := by
  obtain ⟨b, hb⟩ := reduce_sum hp (m := 4) (by decide) (by omega : 4 < p - 1)
  rw [S_factor, hb]
  linear_combination b * fifth p

private theorem paired {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p - 1) :
    let j := p - 1 - 1 - i
    2 * x p i + x p i ^ 2 + (2 * x p j + x p j ^ 2) = x p i ^ 4 := by
  intro j
  have hj : j + 1 < p := by dsimp [j]; omega
  have hd : ((j + 1 : ℕ) : R p) = p - ((i + 1 : ℕ) : R p) := by
    rw [← Nat.cast_sub (by omega : i + 1 ≤ p)]
    congr 1; dsimp [j]; omega
  have e := inv_spec hp j hj
  rw [hd] at e
  have hr : x p i + x p j = x p i * x p j := by
    unfold x
    linear_combination -(p : R p) * u p i * e - (p : R p) * u p j * inv_spec hp i (by omega)
  calc
    _ = (x p i + x p j) ^ 2 := by linear_combination 2 * hr
    _ = x p i ^ 2 * x p j ^ 2 := by rw [hr, mul_pow]
    _ = x p i ^ 4 + x p i ^ 2 * (x p j - x p i) * (x p i + x p j) := by ring
    _ = x p i ^ 4 := by
      rw [hr]; unfold x
      linear_combination (u p i ^ 3 * u p j * (u p j - u p i)) * fifth p

/-- The first two scaled sums cancel by reflection, and the fourth vanishes. -/
theorem harmonic_rel {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    2 * S p 1 (p - 1) + S p 2 (p - 1) = 0 ∧ S p 4 (p - 1) = 0 := by
  refine ⟨?_, S_four hp h⟩
  let f (i : ℕ) := 2 * x p i + x p i ^ 2
  have e : (∑ i ∈ range (p - 1), f i) + (∑ i ∈ range (p - 1), f i) = S p 4 (p - 1) := by
    conv_lhs => rhs; rw [← sum_range_reflect f (p - 1)]
    rw [← sum_add_distrib]; exact sum_congr rfl fun i hi => paired hp (mem_range.mp hi)
  rw [S_four hp h, ← two_mul] at e
  have ez := (unit_two hp (by omega)).mul_left_cancel (e.trans (mul_zero _).symm)
  simpa only [f, S, sum_add_distrib, mul_sum, pow_one] using ez

/-- Alternating signed binomial coefficients. -/
def signChoose (p n k : ℕ) : R p := (-1) ^ k * (n.choose k : ℕ)

/-- Moment with the binomial coefficients of order $n$. -/
def W (p m n : ℕ) : R p := ∑ i ∈ range n, -signChoose p n (i + 1) * x p i ^ m

private theorem moment_step {p : ℕ} (hp : p.Prime) (m n : ℕ) (hn : n + 1 < p) :
    W p (m + 1) (n + 1) = W p (m + 1) n + x p n * W p m (n + 1) := by
  have ext : W p (m + 1) n = ∑ i ∈ range (n + 1), -signChoose p n (i + 1) * x p i ^ (m + 1) := by
    simp [W, sum_range_succ, signChoose]
  rw [ext, W, W, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i hi
  have hi' : i + 1 < p := by have hi_lt := mem_range.mp hi; omega
  have e : ((n + 1 : ℕ) : R p) * (n.choose i : R p) =
      ((n + 1).choose (i + 1) : R p) * ((i + 1 : ℕ) : R p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
  have b : (n.choose i : R p) * x p i = x p n * ((n + 1).choose (i + 1) : R p) := by
    unfold x
    linear_combination (p : R p) * u p i * u p n * e -
      (p : R p) * u p i * (n.choose i : R p) * inv_spec hp n hn +
      (p : R p) * u p n * ((n + 1).choose (i + 1) : R p) * inv_spec hp i hi'
  have pas : ((n + 1).choose (i + 1) : R p) = n.choose i + (n.choose (i + 1) : R p) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
  unfold signChoose; rw [pow_succ (x p i), pow_succ (-1 : R p)]
  linear_combination ((-1 : R p) ^ i * x p i ^ m) * b +
    ((-1 : R p) ^ i * x p i ^ m * x p i) * pas

private theorem W_zero (p n : ℕ) : W p 0 (n + 1) = 1 := by
  have e := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [sum_range_succ'] at e
  have h : (∑ i ∈ range (n + 1),
      (-1 : R p) ^ (i + 1) * ((n + 1).choose (i + 1) : R p)) + 1 = 0 := by
    simpa only [map_add, map_zero, map_one, map_sum, map_mul, map_pow, map_neg,
      map_natCast, Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one] using
      congrArg (Int.castRingHom (R p)) e
  simp only [W, signChoose, pow_zero, mul_one, sum_neg_distrib]
  linear_combination -h

/-- First and second alternating binomial moments. -/
theorem moments {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p) :
    W p 1 n = S p 1 n ∧ 2 * W p 2 n = S p 1 n ^ 2 + S p 2 n := by
  induction n with
  | zero => simp [W, S]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have e := moment_step hp 0 n hn
    rw [W_zero, mul_one] at e
    have h₁' : W p 1 (n + 1) = S p 1 (n + 1) := by rwa [S_succ, pow_one, ← h₁]
    refine ⟨h₁', ?_⟩
    rw [moment_step hp 1 n hn, h₁', S_succ, S_succ, pow_one]
    linear_combination h₂

/-- The signed lower binomial coefficient. -/
abbrev L (p n : ℕ) := signChoose p (p - 1) n

/-- The upper binomial coefficient. -/
abbrev U (p n : ℕ) : R p := (p + n).choose n

/-- The product of the signed lower and upper binomial coefficients. -/
def Q (p n : ℕ) := L p n * U p n

/-- The recurrence for the signed lower binomial coefficient. -/
theorem L_succ {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i + 1 < p) :
    L p (i + 1) = L p i * (1 - x p i) := by
  have e := congrArg (Nat.cast : ℕ → R p) (Nat.choose_succ_right_eq (p - 1) i)
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : i ≤ p - 1), Nat.cast_sub hp.pos,
    Nat.cast_one] at e
  unfold L signChoose x; rw [pow_succ (-1 : R p)]
  linear_combination (norm := (push_cast; ring)) -((-1 : R p) ^ i * u p i) * e +
    ((-1 : R p) ^ i * ((p - 1).choose (i + 1) : R p)) * inv_spec hp i hi +
    ((-1 : R p) ^ i * ((p - 1).choose i : R p)) * inv_spec hp i hi

/-- The recurrence for the upper coefficient. -/
theorem U_succ {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i + 1 < p) :
    U p (i + 1) = U p i * (1 + x p i) := by
  have e := congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq (p + i) i)
  simp only [Nat.cast_mul, Nat.cast_succ, Nat.cast_add] at e
  unfold U x; rw [← Nat.add_assoc]
  linear_combination (norm := (push_cast; ring)) -u p i * e -
    (((p + i + 1).choose (i + 1) : R p) - ((p + i).choose i : R p)) * inv_spec hp i hi

/-- Multiplying the recurrences removes the linear term. -/
theorem Q_succ {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i + 1 < p) :
    Q p (i + 1) = Q p i * (1 - x p i ^ 2) := by
  rw [Q, L_succ hp hi, U_succ hp hi, Q]; ring

/-- The signed coefficient is one at both endpoints. -/
theorem L_end {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : L p (p - 1) = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have he : Even (p - 1) := ⟨k, by omega⟩
  simp [L, signChoose, he.neg_one_pow]

/-- Squaring removes the binomial sign. -/
theorem L_sq (p i : ℕ) : L p i ^ 2 = ((p - 1).choose i : R p) ^ 2 := by
  unfold L signChoose
  rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The binomial sum evaluated in the residue ring. -/
def B (p n : ℕ) : R p := ∑ i ∈ range (n + 1), (n.choose i : R p) ^ 2 * ((n + i).choose i : R p)

/-- Partial sum of the interior terms at the upper index. -/
def F (p n : ℕ) : R p := ∑ i ∈ range n, x p i ^ 2 * (1 + x p i) * L p i * Q p i

/-- Combined interior terms for the two adjacent indices. -/
def G (p n : ℕ) : R p := ∑ i ∈ range n, (x p i - x p i ^ 2 + 2 * x p i ^ 3) * L p i * Q p i

private theorem upper_term {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i + 1 < p) :
    (p.choose (i + 1) : R p) ^ 2 * U p (i + 1) = x p i ^ 2 * (1 + x p i) * L p i * Q p i := by
  have e := congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq (p - 1) i)
  rw [Nat.sub_add_cancel hp.pos] at e
  simp only [Nat.cast_mul] at e
  have h : (p.choose (i + 1) : R p) = x p i * ((p - 1).choose i : R p) := by
    unfold x; linear_combination -u p i * e - (p.choose (i + 1) : R p) * inv_spec hp i hi
  rw [h, U_succ hp hi, mul_pow, ← L_sq, Q]; ring

private theorem lower_term {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i + 1 < p) :
    ((p - 1).choose (i + 1) : R p) ^ 2 * (((p - 1) + (i + 1)).choose (i + 1) : R p) =
      x p i * (1 - x p i) ^ 2 * L p i * Q p i := by
  have e := congrArg (Nat.cast : ℕ → R p) (Nat.choose_succ_right_eq (p + i) i)
  simp only [Nat.add_sub_cancel, Nat.cast_mul] at e
  have h : ((p + i).choose (i + 1) : R p) = x p i * U p i := by
    unfold x U; linear_combination u p i * e - ((p + i).choose (i + 1) : R p) * inv_spec hp i hi
  rw [show p - 1 + (i + 1) = p + i by omega, h, ← L_sq, L_succ hp hi, Q]; ring

private theorem central {p : ℕ} (hp : p.Prime) :
    (p + p).choose p = 2 * (p + (p - 1)).choose (p - 1) := by
  have e := Nat.add_one_mul_choose_eq (p + (p - 1)) (p - 1)
  rw [Nat.add_assoc, Nat.sub_add_cancel hp.pos] at e
  apply Nat.eq_of_mul_eq_mul_right hp.pos
  linear_combination (norm := ring_nf) -e

private def mid (p n : ℕ) : R p := ∑ i ∈ range (p - 1),
  (n.choose (i + 1) : R p) ^ 2 * ((n + (i + 1)).choose (i + 1) : R p)

/-- Separating the endpoints in both finite sums. -/
theorem split_sums {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) :
    B p p = 1 + F p (p - 1) + 2 * Q p (p - 1) ∧
    B p p + B p (p - 1) = 2 + 2 * Q p (p - 1) + G p (p - 1) := by
  have peel (n : ℕ) : (∑ i ∈ range p, (n.choose i : R p) ^ 2 * ((n + i).choose i : R p)) =
      mid p n + 1 := by
    have e := sum_range_succ' (fun i => (n.choose i : R p) ^ 2 * ((n + i).choose i : R p)) (p - 1)
    rw [Nat.sub_add_cancel hp.pos] at e
    simpa [mid] using e
  have upper : mid p p = F p (p - 1) :=
    sum_congr rfl fun i hi => upper_term hp (by have hi_lt := mem_range.mp hi; omega)
  have lower : mid p p + mid p (p - 1) = G p (p - 1) := by
    unfold mid G; rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi
    have hi' : i + 1 < p := by have hi_lt := mem_range.mp hi; omega
    rw [lower_term hp hi']; change _ * U p (i + 1) + _ = _
    rw [upper_term hp hi']; ring
  have a : B p p = mid p p + 1 + 2 * Q p (p - 1) := by
    rw [B, sum_range_succ, peel, Nat.choose_self, central hp, Nat.cast_mul, Q, L_end hp h]
    simp [U]
  have b : B p (p - 1) = mid p (p - 1) + 1 := by rw [B, Nat.sub_add_cancel hp.pos, peel]
  constructor
  · rw [a, upper]; ring
  · linear_combination a + b + lower

/-- The sum of the products of two distinct squared scaled reciprocals. -/
def D (p n : ℕ) : R p := ∑ i ∈ range n, x p i ^ 2 * S p 2 i

/-- The binomial-weighted prefix moment before including the current factor. -/
def T (p m n : ℕ) : R p := ∑ i ∈ range n, L p i * x p i ^ m

private theorem S_dvd (p n : ℕ) : (p : R p) ^ 2 ∣ S p 2 n := by
  apply dvd_sum; intro i _; exact ⟨u p i ^ 2, mul_pow _ _ _⟩

/-- Every term of the double sum contains four powers of the prime. -/
theorem D_dvd (p n : ℕ) : (p : R p) ^ 4 ∣ D p n := by
  apply dvd_sum; intro i _; obtain ⟨b, hb⟩ := S_dvd p i
  exact ⟨u p i ^ 2 * b, by rw [hb]; unfold x; ring⟩

/-- The quadratic product stops after its double sum at fifth-power precision. -/
theorem Q_exp {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) :
    Q p n = 1 - S p 2 n + D p n := by
  induction n with
  | zero => simp [Q, L, U, signChoose, S, D]
  | succ n ih =>
    have hd : D p (n + 1) = D p n + x p n ^ 2 * S p 2 n := sum_range_succ _ _
    rw [Q_succ hp hn, ih (by omega), S_succ, hd]
    obtain ⟨d, hd⟩ := D_dvd p n
    rw [hd]; unfold x; linear_combination -(p : R p) * d * u p n ^ 2 * fifth p

private theorem L_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) : (p : R p) ∣ L p n - 1 := by
  induction n with
  | zero => simp [L, signChoose]
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    exact ⟨b - L p n * u p n, by rw [L_succ hp hn]; unfold x; linear_combination hb⟩

/-- The upper interior sum agrees with the square sum to second order. -/
theorem F_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) :
    (p : R p) ^ 3 ∣ F p n - S p 2 n := by
  unfold F S; rw [← sum_sub_distrib]; apply dvd_sum; intro i hi
  have hi' : i < p := lt_trans (mem_range.mp hi) hn
  obtain ⟨s, hs⟩ := S_dvd p i
  obtain ⟨d, hd⟩ := D_dvd p i
  obtain ⟨l, hl⟩ := L_dvd hp hi'
  have hq : Q p i - 1 = (p : R p) ^ 2 * (-s + p ^ 2 * d) := by
    rw [Q_exp hp hi', hs, hd]; ring
  refine ⟨u p i ^ 2 * (u p i * L p i * Q p i + l * Q p i + p * (-s + p ^ 2 * d)), ?_⟩
  unfold x
  linear_combination (norm := (push_cast; ring))
    ((p : R p) ^ 2 * u p i ^ 2 * Q p i) * hl + ((p : R p) ^ 2 * u p i ^ 2) * hq

/-- The mixed quadratic term is the second elementary symmetric sum of the squares. -/
theorem double_sum (p n : ℕ) : 2 * D p n = S p 2 n ^ 2 - S p 4 n := by
  induction n with
  | zero => simp [D, S]
  | succ n ih =>
    have hd : D p (n + 1) = D p n + x p n ^ 2 * S p 2 n := sum_range_succ _ _
    rw [hd, S_succ, S_succ]; linear_combination ih

/-- The combined interior sum telescopes up to two single moments and one double sum. -/
theorem G_exp {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) :
    G p n = 1 - L p n * Q p n - 2 * T p 2 n + 3 * T p 3 n + 2 * D p n := by
  induction n with
  | zero => simp [G, L, Q, U, signChoose, T, D]
  | succ n ih =>
    have hg : G p (n + 1) = G p n +
        (x p n - x p n ^ 2 + 2 * x p n ^ 3) * L p n * Q p n := sum_range_succ _ _
    have ht (m : ℕ) : T p m (n + 1) = T p m n + L p n * x p n ^ m := sum_range_succ _ _
    have hd : D p (n + 1) = D p n + x p n ^ 2 * S p 2 n := sum_range_succ _ _
    have hn' : n < p := by omega
    rw [hg, ih hn', L_succ hp hn, Q_succ hp hn, ht, ht, hd]
    obtain ⟨s, hs⟩ := S_dvd p n
    obtain ⟨d, hd⟩ := D_dvd p n
    obtain ⟨l, hl⟩ := L_dvd hp hn'
    rw [Q_exp hp hn', hs, hd, sub_eq_iff_eq_add.mp hl]
    unfold x
    ring_nf
    simp only [fifth, pow_eq_zero_of_le (by decide : 5 ≤ 6) (fifth p),
      pow_eq_zero_of_le (by decide : 5 ≤ 7) (fifth p),
      pow_eq_zero_of_le (by decide : 5 ≤ 8) (fifth p), zero_mul, add_zero, sub_zero]

private theorem T_one {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) : T p 1 n = 1 - L p n := by
  induction n with
  | zero => simp [T, L, signChoose]
  | succ n ih =>
    have e : T p 1 (n + 1) = T p 1 n + L p n * x p n ^ 1 := sum_range_succ _ _
    rw [e, ih (by omega), L_succ hp hn]; ring

private theorem moment_diff {p : ℕ} (hp : p.Prime) (m : ℕ) :
    W p m (p - 1) = T p (m + 1) (p - 1) - T p m (p - 1) := by
  unfold W T; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i hi
  change -L p (i + 1) * _ = _
  rw [L_succ hp (by have hi_lt := mem_range.mp hi; omega), pow_succ (x p i)]; ring

private theorem sq_zero {p : ℕ} {b : R p} (h : (p : R p) ^ 3 ∣ b) : b ^ 2 = 0 := by
  obtain ⟨k, rfl⟩ := h
  linear_combination (p : R p) * k ^ 2 * fifth p

private theorem two_congruences {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (p : R p) ^ 3 ∣ B p p - 3 ∧ B p p + B p (p - 1) = 4 := by
  let n := p - 1
  have hn : n < p := by dsimp [n]; omega
  obtain ⟨ha, hab⟩ := split_sums hp (by omega)
  obtain ⟨hs, hs4⟩ := harmonic_rel hp h
  have hdiv := square_div hp (by omega)
  have hsq := sq_zero hdiv
  have hu := unit_two hp (by omega)
  have hs₁ : S p 1 n ^ 2 = 0 := by
    apply (hu.pow 2).mul_left_cancel
    linear_combination (2 * S p 1 n - S p 2 n) * hs + hsq
  have hd : D p n = 0 := by
    apply hu.mul_left_cancel
    linear_combination double_sum p n + hsq - hs4
  have hq : Q p n = 1 - S p 2 n := by rw [Q_exp hp hn, hd, add_zero]
  have hl : L p n = 1 := L_end hp (by omega)
  have ht : T p 1 n = 0 := by rw [T_one hp hn, hl, sub_self]
  obtain ⟨hm₁, hm₂⟩ := moments hp n hn
  have ht₂ : T p 2 n = S p 1 n := by linear_combination hm₁ - moment_diff hp 1 + ht
  have ht₃ : 2 * T p 3 n = 2 * S p 1 n + S p 2 n := by
    linear_combination hm₂ - 2 * moment_diff hp 2 + 2 * ht₂ + hs₁
  constructor
  · obtain ⟨s, he⟩ := hdiv
    obtain ⟨f, hf⟩ := F_dvd hp hn
    exact ⟨f - s, by linear_combination ha + 2 * hq + hf - he⟩
  · apply hu.mul_left_cancel
    have hg := G_exp hp hn
    rw [hl, one_mul, hd, mul_zero, add_zero] at hg
    linear_combination 2 * hab + 2 * hg + 2 * hq - 4 * ht₂ + 3 * ht₃ + hs

/-- The cube product for primes at least seven in the residue ring. -/
theorem cube_product {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) : B p p ^ 3 * B p (p - 1) = 27 := by
  obtain ⟨hd, hs⟩ := two_congruences hp h
  have hn := sq_zero hd
  have hb : B p (p - 1) = 4 - B p p := by linear_combination hs
  rw [hb]
  linear_combination -(B p p ^ 2 + 2 * B p p + 3) * hn

/-- **Apéry cube-product identity in the residue ring.** For a prime $p\ge 7$, let
$A_n=\sum_{k=0}^n\binom{n}{k}^2\binom{n+k}{k}$ in $\mathbb{Z}/p^5\mathbb{Z}$.
Then $A_p^3 A_{p-1}=27$. Bala conjectures the congruence for every odd prime; the elementary
proof here treats primes at least seven.

Source: [P. Bala, *OEIS A357506* (revision 12, first comment, October 2022)][oeisA357506]. -/
public theorem cubeProduct_eq {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    let a (n : ℕ) : ZMod (p ^ 5) := ∑ k ∈ range (n + 1),
      (n.choose k : ZMod (p ^ 5)) ^ 2 * ((n + k).choose k : ZMod (p ^ 5))
    a p ^ 3 * a (p - 1) = 27 :=
  cube_product hp h

end MathlibExt.NumberTheory.OeisA357506
