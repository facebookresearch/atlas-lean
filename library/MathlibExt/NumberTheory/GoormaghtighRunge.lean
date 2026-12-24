/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial approximations to roots of repunits

A polynomial with natural coefficients can approximate the scaled `d`th root of a repunit
with error at most `D / x` at base `x`. We check this by comparing the coefficients of its
`d`th power with those of the scaled repunit. For two representations of one number this
bounds the difference of two integers, even though neither root need be an integer.
-/

namespace MetaMathlibExt.Goormaghtigh

open Finset

-- `Nat.ofDigits` evaluates the coefficients in increasing degree, without a digit bound.

namespace rootCheck

/-- Add coefficient lists, extending the shorter list with zeros. -/
@[expose] public def plus : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | c :: p, e :: q => (c + e) :: plus p q

/-- Multiply coefficient lists by convolution. -/
@[expose] public def times : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: p, q => plus (q.map (c * ·)) (0 :: times p q)

/-- Coefficient list for the power used by the root check. -/
@[expose] public def power (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => times p (power p d)

end rootCheck

open rootCheck

private lemma eval_plus (x : ℕ) (p q : List ℕ) :
    Nat.ofDigits x (plus p q) = Nat.ofDigits x p + Nat.ofDigits x q := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons c p ih => cases q <;> simp [plus, Nat.ofDigits_cons, ih]; ring

private lemma eval_times (x : ℕ) (p q : List ℕ) :
    Nat.ofDigits x (times p q) = Nat.ofDigits x p * Nat.ofDigits x q := by
  induction p with
  | nil => simp [times]
  | cons c p ih =>
    rw [times, eval_plus, ← Nat.mul_ofDigits, Nat.ofDigits_cons, ih, Nat.ofDigits_cons]
    ring

private lemma eval_power (x d : ℕ) (p : List ℕ) :
    Nat.ofDigits x (power p d) = Nat.ofDigits x p ^ d := by
  induction d with
  | zero => simp [power]
  | succ d ih => rw [power, eval_times, ih, pow_succ']

private lemma eval_replicate (x n c : ℕ) :
    Nat.ofDigits x (List.replicate n c) = c * ∑ i ∈ range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, sum_range_succ', pow_zero]
    simp_rw [pow_succ]
    rw [← sum_mul]
    ring

private lemma eval_le (x c : ℕ) (p : List ℕ) (h : ∀ z ∈ p, z ≤ c) :
    Nat.ofDigits x p ≤ Nat.ofDigits x (List.replicate p.length c) := by
  induction p with
  | nil => simp
  | cons z p ih =>
    rw [List.length_cons, List.replicate_succ, Nat.ofDigits_cons, Nat.ofDigits_cons]
    exact Nat.add_le_add (h z List.mem_cons_self)
      (Nat.mul_le_mul_left x (ih fun a ha => h a (List.mem_cons_of_mem z ha)))

/-- Check an approximation to the `d`th root of the length `m` repunit scaled by `D`.
The high coefficients of the power must agree exactly, and its low coefficients must not
exceed the corresponding coefficients of the scaled repunit. -/
@[expose] public def rootCheck (m d D : ℕ) (p : List ℕ) : Bool :=
  let a := (m - 1) / d
  let t := a * (d - 1)
  let v := power p d
  p.drop a == [D] && (p.take a).length == a &&
    (v.take t).length == t && (v.take t).all (· ≤ D ^ d) &&
    v.drop t == (List.replicate m (D ^ d)).drop t

private lemma approximation {m d D : ℕ} {p : List ℕ} (x : ℕ) (hc : rootCheck m d D p) :
    let a := (m - 1) / d
    let N := D ^ d * ∑ i ∈ range m, x ^ i
    D * x ^ a ≤ Nat.ofDigits x p ∧ Nat.ofDigits x p ^ d ≤ N ∧
      N ≤ Nat.ofDigits x p ^ d + D ^ d * ∑ i ∈ range (a * (d - 1)), x ^ i := by
  simp only [rootCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp, ha⟩, ht⟩, hle⟩, he⟩ := hc
  let a := (m - 1) / d
  let t := a * (d - 1)
  let v := power p d
  let r := List.replicate m (D ^ d)
  refine ⟨?_, ?_⟩
  · conv => rhs; rw [← List.take_append_drop a p, Nat.ofDigits_append, hp, ha]
    simp [mul_comm]
  have hlen : t ≤ m := by
    have := Nat.mul_le_mul_left a (Nat.sub_le d 1)
    exact this.trans ((Nat.div_mul_le_self (m - 1) d).trans (Nat.sub_le m 1))
  have hr : (r.take t).length = t := by simp [r, min_eq_left hlen]
  have hb := eval_le x (D ^ d) (v.take t) hle
  rw [ht, eval_replicate] at hb
  have hr' : r.take t = List.replicate t (D ^ d) := by simp [r, min_eq_left hlen]
  have hv : Nat.ofDigits x p ^ d =
      Nat.ofDigits x (v.take t) + x ^ t * Nat.ofDigits x (r.drop t) := by
    rw [← eval_power, ← List.take_append_drop t (power p d), Nat.ofDigits_append, ht, he]
  have hN : D ^ d * ∑ i ∈ range m, x ^ i =
      D ^ d * (∑ i ∈ range t, x ^ i) + x ^ t * Nat.ofDigits x (r.drop t) := by
    conv =>
      lhs
      rw [← eval_replicate]
      change Nat.ofDigits x r
      rw [← List.take_append_drop t r, Nat.ofDigits_append, hr, hr', eval_replicate]
  rw [hv, hN]
  refine ⟨Nat.add_le_add_right hb _, ?_⟩
  rw [add_comm (D ^ d * _), add_assoc]
  exact Nat.le_add_left _ _

private lemma geom_bound {x : ℕ} (hx : 2 ≤ x) (t : ℕ) :
    x * (∑ i ∈ range t, x ^ i) ≤ 2 * x ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ t) hx]

private lemma slope (P v d : ℕ) (hd : 2 ≤ d) :
    P ^ d + 2 * P ^ (d - 1) * v ≤ (P + v) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add, pow_add, show 2 + k - 1 = 1 + k by omega, pow_add, pow_one]
  calc
    _ ≤ (P + v) ^ 2 * P ^ k := by nlinarith [Nat.zero_le (v ^ 2 * P ^ k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right P v) k)

/-- For `x ≥ 2`, `D > 0` and `d ≥ 2`, if `Q ^ d` is at most `D ^ d` times the length-`m`
repunit at `x`, then `Q` exceeds the value of any polynomial passing `rootCheck m d D` by
at most `D / x`. The bound is written without division. -/
public theorem root_gap {m d D x Q : ℕ} {p : List ℕ} (hx : 2 ≤ x) (hD : 0 < D) (hd : 2 ≤ d)
    (hc : rootCheck m d D p) (hq : Q ^ d ≤ D ^ d * ∑ i ∈ range m, x ^ i) :
    x * Q ≤ x * Nat.ofDigits x p + D := by
  obtain ⟨hp, -, he⟩ := approximation x hc
  let P := Nat.ofDigits x p
  let a := (m - 1) / d
  by_cases h : Q ≤ P
  · exact (Nat.mul_le_mul_left x h).trans (Nat.le_add_right _ _)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  have hv : 2 * (D * x ^ a) ^ (d - 1) * v ≤ D ^ d * ∑ i ∈ range (a * (d - 1)), x ^ i := by
    have hs := (slope P v d hd).trans (hq.trans he)
    exact (Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp _))).trans
      (Nat.le_of_add_le_add_left hs)
  rw [mul_add]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (D * x ^ a) ^ (d - 1) by positivity)
  calc
    _ = x * (2 * (D * x ^ a) ^ (d - 1) * v) := by ring
    _ ≤ x * (D ^ d * (∑ i ∈ range (a * (d - 1)), x ^ i)) := Nat.mul_le_mul_left _ hv
    _ = D ^ d * (x * ∑ i ∈ range (a * (d - 1)), x ^ i) := by ring
    _ ≤ D ^ d * (2 * x ^ (a * (d - 1))) := Nat.mul_le_mul_left _ (geom_bound hx _)
    _ = _ := by
      rw [pow_mul, mul_pow, show D ^ d = D ^ (d - 1) * D by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
      ring

private lemma gap_div {X z P Q D : ℕ} (hX : 0 < X) (hz : X ≤ z)
    (h : z * Q ≤ z * P + D) : Q ≤ P + D / X := by
  by_cases hq : Q ≤ P
  · exact hq.trans (Nat.le_add_right ..)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hq)
  rw [mul_add] at h
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le hX).2
  rw [mul_comm]
  exact (Nat.mul_le_mul_right v hz).trans (Nat.le_of_add_le_add_left h)

/-- For equal repunits in bases `2 ≤ x < y` with `0 < X ≤ x`, `D > 0` and `d ≥ 2`, shift
the difference of the two checked polynomial approximations by `D / X`. The result is a
natural number at most `2 * (D / X)`. -/
public theorem shifted_gap {m n d D x y X : ℕ} {p q : List ℕ} (hx : 2 ≤ x) (hxy : x < y)
    (hX : 0 < X) (hXx : X ≤ x) (hD : 0 < D) (hd : 2 ≤ d)
    (hp : rootCheck m d D p) (hq : rootCheck n d D q)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i) :
    ∃ u < 2 * (D / X) + 1, u + Nat.ofDigits y q = D / X + Nat.ofDigits x p := by
  have h₁ := (approximation x hp).2.1
  have h₂ := (approximation y hq).2.1
  rw [heq] at h₁
  rw [← heq] at h₂
  have := gap_div hX hXx (root_gap hx hD hd hp h₂)
  have := gap_div hX (hXx.trans hxy.le) (root_gap (hx.trans hxy.le) hD hd hq h₁)
  exact ⟨D / X + Nat.ofDigits x p - Nat.ofDigits y q, by omega, by omega⟩

end MetaMathlibExt.Goormaghtigh
