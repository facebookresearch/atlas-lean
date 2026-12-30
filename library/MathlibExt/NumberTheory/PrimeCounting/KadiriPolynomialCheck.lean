/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coefficient comparison for bivariate polynomials with natural coefficients

A base-`2^1024` digit at position `i + 37 * j` records the coefficient of `X^i Y^j`.
The comparison checks degree and size bounds as well as the sign bits of a difference.
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Finset

/-- The natural number `(b ^ m - 1) / (b - 1) * h`, with natural-number subtraction and division.
For `b > 1` it is the sum of `h * b ^ i` over `i < m`. -/
def mask (b h m : ℕ) := (b ^ m - 1) / (b - 1) * h

private theorem mask_succ {b : ℕ} (hb : 1 < b) (h m : ℕ) :
    mask b h (m + 1) = h + b * mask b h m := by
  have he (n : ℕ) : (b ^ n - 1) / (b - 1) = ∑ i ∈ range n, b ^ i := by
    have hh := geom_sum_mul_add (b - 1) n
    rw [Nat.sub_add_cancel hb.le] at hh
    rw [← hh, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  rw [mask, mask, he, he, geom_sum_succ]
  ring

private theorem digit_small {r k m : ℕ} (hr : r < (2 ^ (k + 1)) ^ m)
    (hc : r &&& mask (2 ^ (k + 1)) (2 ^ k) m = 0) (i : ℕ) :
    r / (2 ^ (k + 1)) ^ i % (2 ^ (k + 1)) < 2 ^ k := by
  have hh : 0 < 2 ^ k := by positivity
  have hb : 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hl : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  induction m generalizing i r with
  | zero =>
    rw [pow_zero] at hr
    simp [show r = 0 by omega, hh]
  | succ m ih =>
    rw [mask_succ hb] at hc
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one]
      have ht := congrArg (fun n => n % 2 ^ (k + 1)) hc
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
        Nat.zero_mod] at ht
      have hbit := congrArg (fun n : ℕ => n.testBit k) ht
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.and_true,
        Nat.zero_testBit] at hbit
      by_contra! hn
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hn
      have hu' : u < 2 ^ k := by
        have := Nat.mod_lt r (by positivity : 0 < 2 ^ (k + 1))
        rw [hu, pow_succ] at this
        omega
      rw [hu, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hu'] at hbit
      contradiction
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih
      · rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ]
      · have ht := congrArg (fun n => n / 2 ^ (k + 1)) hc
        simpa only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ (by positivity :
          0 < 2 ^ (k + 1)), Nat.div_eq_of_lt hl, zero_add, Nat.zero_div] using ht

private theorem le_digit_add {a r b : ℕ}
    (ha : ∀ i, a / b ^ i % b < b / 2) (hr : ∀ i, r / b ^ i % b < b / 2) (i : ℕ) :
    a / b ^ i % b ≤ (a + r) / b ^ i % b := by
  have h (j : ℕ) : a / b ^ j % b + r / b ^ j % b < b := by have := ha j; have := hr j; omega
  have hdiv : (a + r) / b ^ i = a / b ^ i + r / b ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      have he := Nat.mod_add_div (a / b ^ i) b
      have he' := Nat.mod_add_div (r / b ^ i) b
      apply Nat.div_eq_of_lt_le <;> simp only [Nat.mul_add, Nat.mul_one, mul_comm _ b] <;>
        have := h i <;> omega
  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt (h i)]
  omega

private theorem coeff {α : Type} [Fintype α] (e : α → ℕ) {b : ℕ} (hc : Fintype.card α < b)
    (i : ℕ) : (∑ a, b ^ e a) / b ^ i % b = #{a | e a = i} := by
  have hb : 0 < b := by omega
  have hs : (∑ a with e a < i, b ^ e a) < b ^ i := by
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ']
      refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (b ^ i) fun a ha =>
        Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_filter.mp ha).2)) ?_
      rw [smul_eq_mul]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (card_filter_le _ _) (by simpa))
        (by positivity)
  have hhi : b ^ i * b ∣ ∑ a with i < e a, b ^ e a := by
    rw [← pow_succ]
    exact Finset.dvd_sum fun a ha => pow_dvd_pow b (mem_filter.mp ha).2
  obtain ⟨u, hu⟩ := hhi
  have he : (∑ a, b ^ e a) = (∑ a with e a < i, b ^ e a) +
      b ^ i * (#{a | e a = i} + b * u) := by
    rw [mul_add, ← mul_assoc, ← hu, mul_comm (b ^ i), ← smul_eq_mul, ← sum_const,
      sum_filter, sum_filter, sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (e a) i with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (card_filter_le _ _) (by simpa)

/-- The radix `2 ^ 1024` of the packed encoding. -/
def base : ℕ := 2 ^ (1023 + 1)

/-- Encoded value, sum of coefficients, and degree bound in the first variable. -/
structure Packed where
  /-- The natural number encoding the polynomial. -/
  code : ℕ
  /-- The sum of the coefficients. -/
  mass : ℕ
  /-- A bound for the degree in the first variable. -/
  degree : ℕ

namespace Packed

/-- The packed constant polynomial `n`: code `n`, coefficient sum `n` and degree bound `0`. -/
def C (n : ℕ) : Packed := ⟨n, n, 0⟩

/-- The packed first variable: code `base`, coefficient sum `1` and degree bound `1`. -/
def X : Packed := ⟨base, 1, 1⟩

/-- The packed second variable: code `base ^ 37`, coefficient sum `1` and degree bound `0` in the
first variable. -/
def Y : Packed := ⟨base ^ 37, 1, 0⟩

/-- Addition of packed polynomials adds the codes and the coefficient sums, and takes the maximum of
the degree bounds. -/
instance instAdd : Add Packed := ⟨fun p q =>
  ⟨p.code + q.code, p.mass + q.mass, max p.degree q.degree⟩⟩

/-- Multiplication of packed polynomials multiplies the codes and the coefficient sums, and adds the
degree bounds. -/
instance instMul : Mul Packed := ⟨fun p q =>
  ⟨p.code * q.code, p.mass * q.mass, p.degree + q.degree⟩⟩

/-- The packed integer and the real value are sums of the same monomials. -/
def Rep (x y : ℝ) (p : Packed) (v : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (i j : α → ℕ),
    Fintype.card α = p.mass ∧ (∀ a, i a ≤ p.degree) ∧
    p.code = ∑ a, base ^ (i a + 37 * j a) ∧ v = ∑ a, x ^ i a * y ^ j a

variable {x y v w : ℝ} {p q : Packed}

/-- For all real `x` and `y`, the packed constant `C n` represents the real number `n`. -/
theorem rep_C (n : ℕ) : Rep x y (C n) n := by
  refine ⟨Fin n, inferInstance, fun _ => 0, fun _ => 0, ?_⟩
  simp [C]

/-- For all real `x` and `y`, the packed variable `X` represents `x`. -/
theorem rep_X : Rep x y X x := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, ?_⟩
  simp [X]

/-- For all real `x` and `y`, the packed variable `Y` represents `y`. -/
theorem rep_Y : Rep x y Y y := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, ?_⟩
  simp [Y]

/-- If `p` represents `v` and `q` represents `w` at the same real point `(x, y)`, then `p + q`
represents `v + w` there. -/
theorem Rep.add (hp : Rep x y p v) (hq : Rep x y q w) : Rep x y (p + q) (v + w) := by
  obtain ⟨α, _, i, j, ha, hi, he, rfl⟩ := hp
  obtain ⟨β, _, k, l, hb, hk, hf, rfl⟩ := hq
  refine ⟨α ⊕ β, inferInstance, Sum.elim i k, Sum.elim j l, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_sum (α := α) (β := β)).trans (congrArg₂ Nat.add ha hb)
  · rintro (a | b)
    · exact (hi a).trans (le_max_left _ _)
    · exact (hk b).trans (le_max_right _ _)
  · rw [Fintype.sum_sum_type]; exact congrArg₂ Nat.add he hf
  · rw [Fintype.sum_sum_type]; rfl

/-- If `p` represents `v` and `q` represents `w` at the same real point `(x, y)`, then `p * q`
represents `v * w` there. -/
theorem Rep.mul (hp : Rep x y p v) (hq : Rep x y q w) : Rep x y (p * q) (v * w) := by
  obtain ⟨α, _, i, j, ha, hi, he, rfl⟩ := hp
  obtain ⟨β, _, k, l, hb, hk, hf, rfl⟩ := hq
  refine ⟨α × β, inferInstance, fun a => i a.1 + k a.2, fun a => j a.1 + l a.2, ?_,
    fun a => Nat.add_le_add (hi _) (hk _), ?_, ?_⟩
  · exact (Fintype.card_prod α β).trans (congrArg₂ Nat.mul ha hb)
  · change p.code * q.code = _
    rw [he, hf, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← pow_add, mul_add]; congr 1; omega
  · rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [pow_add, pow_add]; ring

/-- Coefficientwise comparison of two packed polynomials. -/
def check (p q : Packed) : Bool :=
  p.degree < 37 && q.degree < 37 && p.mass < 2 ^ 1023 && q.mass < 2 ^ 1023 &&
    p.code ≤ q.code && q.code - p.code < base ^ 1332 &&
    (q.code - p.code) &&& mask base (2 ^ 1023) 1332 == 0

private theorem rep_sum {α : Type} [Fintype α] (i j : α → ℕ) (hi : ∀ a, i a < 37)
    (s : Finset ℕ) (hs : ∀ a, i a + 37 * j a ∈ s) :
    ∑ a, x ^ i a * y ^ j a = ∑ n ∈ s,
      (#{a | i a + 37 * j a = n} : ℝ) * (x ^ (n % 37) * y ^ (n / 37)) := by
  rw [← sum_fiberwise_of_maps_to (g := fun a => i a + 37 * j a) (fun a _ => hs a)]
  refine sum_congr rfl fun n _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha => ?_
  have hn := (mem_filter.mp ha).2
  rw [← hn, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
    Nat.mod_eq_of_lt (hi a), Nat.div_eq_of_lt (hi a), zero_add]

/-- If `p` represents `v` and `q` represents `w` at the same point `(x, y)`, `x ≥ 0`, `y ≥ 0`,
and `check p q` is true, then `v ≤ w`. -/
theorem Rep.le (hp : Rep x y p v) (hq : Rep x y q w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : check p q) : v ≤ w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hd, hd'⟩, hm⟩, hm'⟩, hv⟩, hr⟩, hh⟩ := hc
  obtain ⟨α, _, i, j, ha, hi, he, rfl⟩ := hp
  obtain ⟨β, _, k, l, hb, hk, hf, rfl⟩ := hq
  let s := univ.image (fun a => i a + 37 * j a) ∪ univ.image (fun b => k b + 37 * l b)
  rw [rep_sum i j (fun a => (hi a).trans_lt hd) s (fun a => mem_union_left _
    (mem_image_of_mem _ (mem_univ a))), rep_sum k l (fun a => (hk a).trans_lt hd') s
      (fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ a)))]
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hl : 2 ^ 1023 < base := by decide +kernel
  have hhalf : base / 2 = 2 ^ 1023 := by decide +kernel
  have h1 (n : ℕ) : p.code / base ^ n % base = #{a | i a + 37 * j a = n} := by
    rw [he, coeff _ (ha.trans_lt (hm.trans hl))]
  have h2 (n : ℕ) : q.code / base ^ n % base = #{a | k a + 37 * l a = n} := by
    rw [hf, coeff _ (hb.trans_lt (hm'.trans hl))]
  apply Nat.cast_le.mpr
  rw [← h1, ← h2]
  have h3 (n : ℕ) : p.code / base ^ n % base < base / 2 := by
    rw [h1, hhalf]
    exact (card_filter_le _ _).trans_lt (by rw [card_univ, ha]; exact hm)
  have h4 (n : ℕ) : (q.code - p.code) / base ^ n % base < base / 2 := by
    rw [hhalf]
    unfold base at hr hh ⊢
    exact digit_small (r := q.code - p.code) (k := 1023) (m := 1332) hr hh n
  have h := le_digit_add h3 h4 n
  rwa [Nat.add_sub_of_le hv] at h

end Packed

end MetaMathlibExt.KadiriZeroFreeRegionRefined
