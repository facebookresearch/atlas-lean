/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace InformationTheory

private lemma slotBounds (k l : ℕ) :
    1 + ((k - l : ℕ) : ℝ) - ((l - k : ℕ) : ℝ) / 2 ≤ (2 : ℝ) ^ k / 2^l ∧
    ((k - l : ℕ) : ℝ) < (2 : ℝ) ^ k / 2^l := by
  by_cases hl : k ≤ l
  · obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
    have e : (2 : ℝ) ^ k / 2^(k+d) = 1 / 2^d := by
      rw [pow_add]
      field_simp
    simp only [show k - (k + d) = 0 by omega, show k + d - k = d by omega,
      e, Nat.cast_zero, add_zero]
    constructor
    · by_cases hd : d < 2
      · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> norm_num
      · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
        exact (show 1 - (d : ℝ) / 2 ≤ 0 by linarith).trans (by positivity)
    · positivity
  · obtain ⟨d, rfl⟩ : ∃ d, k = l + d := ⟨k - l, by omega⟩
    have e : (2 : ℝ) ^ (l+d) / 2^l = 2^d := by
      rw [pow_add]
      field_simp
    have grow (n : ℕ) : 1 + (n : ℝ) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [show 0 ≤ (n : ℝ) by positivity]
    simp only [show l + d - l = d by omega, show l - (l + d) = 0 by omega,
      Nat.cast_zero, zero_div, sub_zero, e]
    exact ⟨grow d, by linarith [grow d]⟩

private lemma sufficient {X : Type*} [Fintype X] (k : ℕ)
    (hc : Fintype.card X = 2 ^ k) (w : X → ℝ) (a b z : X)
    (ha : 0 ≤ w a) (hab : w a ≤ w b) (hb : ∀ x, x ≠ a → w b ≤ w x)
    (hz : ∀ x, w x ≤ w z) (hpair : w z ≤ w a + w b)
    (L : X → ℕ) (hK : (∑ x, 1 / (2 : ℝ) ^ (L x)) ≤ 1) :
    (∑ x, w x * (k : ℝ)) ≤ ∑ x, w x * (L x : ℝ) := by
  classical
  let s (x : X) := k - L x
  let t (x : X) := L x - k
  let u (x : X) := if x = a then 0 else t x
  let slot (x : X) := (2 : ℝ) ^ k / 2^(L x)
  let S : ℝ := ∑ x, (s x : ℝ)
  let T : ℝ := ∑ x, (t x : ℝ)
  let U : ℝ := ∑ x, (u x : ℝ)
  have hcR : (Fintype.card X : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hc
  have budget : (∑ x, slot x) ≤ ∑ _x : X, (1 : ℝ) := by
    calc
      _ = (2 : ℝ) ^ k * ∑ x, 1 / (2 : ℝ) ^ (L x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [slot]
        ring
      _ ≤ (2 : ℝ) ^ k := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hK (show 0 ≤ (2 : ℝ) ^ k by positivity)
      _ = _ := by simp [hcR]
  have both (x : X) : 1 + (s x : ℝ) - (t x : ℝ) / 2 ≤ slot x :=
    (slotBounds k (L x)).1
  have strict (x : X) : (s x : ℝ) < slot x := (slotBounds k (L x)).2
  have mass :
      (∑ x, (1 + (s x : ℝ) - (t x : ℝ) / 2)) ≤ ∑ _x : X, (1 : ℝ) :=
    (Finset.sum_le_sum (fun x _ => both x)).trans budget
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at mass
  have twice : 2 * S ≤ T := by
    dsimp only [S, T]
    linarith only [mass]
  -- The exceptional letter still consumes strictly positive Kraft space.
  have rem :
      (∑ x, (1 + (s x : ℝ) - (u x : ℝ))) <
        ∑ x, (slot x + (if x = a then (1 : ℝ) else 0)) := by
    apply Finset.sum_lt_sum
    · intro x _
      by_cases h : x = a
      · subst x
        simp only [u, ite_true, Nat.cast_zero, sub_zero]
        linarith only [strict a]
      · simp only [u, ite_eq_right h, add_zero]
        linarith only [both x, Nat.cast_nonneg (α := ℝ) (t x)]
    · refine ⟨a, Finset.mem_univ _, ?_⟩
      simp only [u, ite_true, Nat.cast_zero, sub_zero]
      linarith only [strict a]
  have unit : (∑ x : X, if x = a then (1 : ℝ) else 0) = 1 := by simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, unit] at rem
  have rlt : (∑ x, (s x : ℝ)) < (∑ x, (u x : ℝ)) + 1 := by
    linarith only [rem, budget]
  have nlt : (∑ x, s x) < (∑ x, u x) + 1 := by exact_mod_cast rlt
  have rest : S ≤ U := by
    dsimp only [S, U]
    exact_mod_cast (show (∑ x, s x) ≤ ∑ x, u x by omega)
  have gain : (∑ x, w x * (s x : ℝ)) ≤ ∑ x, w x * (t x : ℝ) := by
    calc
      _ ≤ w z * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hz x) (by positivity)
      _ ≤ (w a + w b) * S :=
        mul_le_mul_of_nonneg_right hpair (by dsimp only [S]; positivity)
      _ = w a * (2 * S) + (w b - w a) * S := by ring
      _ ≤ w a * T + (w b - w a) * U :=
        add_le_add (mul_le_mul_of_nonneg_left twice ha)
          (mul_le_mul_of_nonneg_left rest (sub_nonneg.mpr hab))
      _ ≤ _ := by
        dsimp only [T, U]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        by_cases h : x = a
        · subst x
          simp [u]
        · simp only [u, ite_eq_right h]
          calc
            _ = w b * (t x : ℝ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hb x h) (by positivity)
  have len (x : X) : (L x : ℝ) = k + (t x : ℝ) - (s x : ℝ) := by
    have eq : L x + s x = k + t x := by dsimp only [s, t]; omega
    have eq' : (L x : ℝ) + (s x : ℝ) = (k : ℝ) + (t x : ℝ) := by
      exact_mod_cast eq
    linarith
  have cost :
      (∑ x, w x * (L x : ℝ)) =
        (∑ x, w x * (k : ℝ)) + (∑ x, w x * (t x : ℝ)) -
          ∑ x, w x * (s x : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [len x]
    ring
  linarith only [gain, cost]

private def changed {X : Type*} [DecidableEq X] (k : ℕ) (a b z x : X) : ℕ :=
  if x = z then k else if x = a ∨ x = b then k + 2 else k + 1

private lemma changedSum {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (a b z : X) (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (F : X → ℕ → ℝ) :
    (∑ x, F x (changed k a b z x)) = (∑ x, F x (k + 1)) +
      (F z k - F z (k + 1)) + (F a (k + 2) - F a (k + 1)) +
      (F b (k + 2) - F b (k + 1)) := by
  have split (x : X) : F x (changed k a b z x) = F x (k + 1) +
      (if x = z then F z k - F z (k + 1) else 0) +
      (if x = a then F a (k + 2) - F a (k + 1) else 0) +
      (if x = b then F b (k + 2) - F b (k + 1) else 0) := by
    by_cases hx : x = z <;> by_cases ax : x = a <;> by_cases bx : x = b <;>
      simp_all [changed]
  simp_rw [split]
  simp [Finset.sum_add_distrib]

/-- **When is fixed-width binary prefix coding optimal?**
Let a finite alphabet have `2^(k+1)` letters, with real weights `w`. Let `a` be a lightest
letter with `0 ≤ w a` (so every weight is nonnegative), let `b ≠ a` be a lightest letter among
the others, and let `z`, distinct from both, be a heaviest letter; since `a`, `b`, `z` are
distinct, the alphabet has at least four letters. The constant width `k+1` minimizes weighted
length over all natural lengths with Kraft sum at most one exactly when `w z ≤ w a + w b`.
The weights need not be normalized, and ties and zero weights are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.3, (10.12), p. 209, identifies the binary prefix-length problem
with integer Kraft optimization; Theorem 10.11, p. 210, states Huffman optimality.
The fixed-width criterion and its direct Kraft proof are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_width_optimal_iff {X : Type*} [Fintype X] (k : ℕ)
    (hc : Fintype.card X = 2 ^ (k + 1)) (w : X → ℝ) (a b z : X)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (ha : 0 ≤ w a) (hmin : ∀ x, w a ≤ w x)
    (hsecond : ∀ x, x ≠ a → w b ≤ w x) (hmax : ∀ x, w x ≤ w z) :
    (∀ L : X → ℕ, (∑ x, 1 / (2 : ℝ) ^ (L x)) ≤ 1 →
      (∑ x, w x * ((k + 1 : ℕ) : ℝ)) ≤ ∑ x, w x * (L x : ℝ)) ↔
      w z ≤ w a + w b := by
  classical
  constructor
  · intro best
    have hcR : (Fintype.card X : ℝ) = (2 : ℝ) ^ (k+1) := by exact_mod_cast hc
    have hK : (∑ x, 1 / (2 : ℝ) ^ (changed k a b z x)) = 1 := by
      have e := changedSum k a b z hab hza hzb (fun _ l => 1 / (2 : ℝ) ^ l)
      rw [e]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcR, pow_succ]
      field_simp; ring
    have cmp := best (changed k a b z) hK.le
    have e := changedSum k a b z hab hza hzb (fun x l => w x * (l : ℝ))
    rw [e] at cmp
    push_cast at cmp
    nlinarith only [cmp]
  · intro h L hL
    exact sufficient (k + 1) hc w a b z ha (hmin b) hsecond hmax h L hL

end InformationTheory
