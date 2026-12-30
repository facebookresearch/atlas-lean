/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Capacity
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rewards for pauses in a guard chain

Number both the cuts and the omitted slots from zero. Each marked pause consumes
an interval `[u i,v i)` of omitted slots. If a nonempty interval is centered on
its cut, strict convexity bounds its reward by the sum over the interval.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

/-- Reward per omitted slot at zero-based cut `i` for a packing with `P+1` bins. -/
def prize (P i : ℕ) := (P + 1) ^ 3 + (i + 1) ^ 2

/-- Sum of the first `k` rewards for a packing with `P+1` bins. -/
def budget (P k : ℕ) := ∑ i ∈ range k, prize P i

/-- Disjoint intervals in increasing order, all contained in `[0,P)`. -/
structure Pauses (P : ℕ) (u v : ℕ → ℕ) : Prop where
  /-- Endpoints of each interval are ordered. -/
  le : ∀ i < P, u i ≤ v i
  /-- Every interval ends by the last permitted boundary. -/
  bound : ∀ i < P, v i ≤ P
  /-- An interval ends no later than the next one begins. -/
  next : ∀ i, i + 1 < P → v i ≤ u (i + 1)

variable {P : ℕ} {u v : ℕ → ℕ}

/-- For ordered pauses in `[0,P)`, the total increase of any monotone natural-valued
function on the intervals is at most its value at `P`. -/
theorem Pauses.total_le (h : Pauses P u v) {f : ℕ → ℕ} (hf : Monotone f) :
    ∑ i ∈ range P, (f (v i) - f (u i)) ≤ f P := by
  suffices ∀ n ≤ P, ∀ t, (∀ i, n = i + 1 → v i ≤ t) →
      ∑ i ∈ range n, (f (v i) - f (u i)) ≤ f t from
    this P le_rfl P (fun i hi => h.bound i (by omega))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn t ht
    have hl := ih (by omega) (u n) (fun i hi => by subst n; exact h.next i hn)
    have := hf (h.le n hn)
    have := hf (ht n rfl)
    rw [sum_range_succ]
    omega

private theorem pair_bound (P a b i : ℕ) (h : a + b = 2 * i) :
    2 * prize P i ≤ prize P a + prize P b ∧
      (2 * prize P i = prize P a + prize P b → a = i) := by
  have he : (a + b + 2) ^ 2 = (2 * i + 2) ^ 2 := by rw [h]
  unfold prize
  constructor
  · nlinarith [sq_nonneg ((a : ℤ) - b)]
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with ha | ha
    · have hb : a < b := by omega
      nlinarith [Nat.mul_le_mul (show a + 1 ≤ b from hb) hb]
    · have hb : b < a := by omega
      nlinarith [Nat.mul_le_mul (show b + 1 ≤ a from hb) hb]

/-- For `h` slots starting at `a`, if the interval is empty or centered at `i`, the
reward for its center is bounded by the budget increase. Equality requires `h ≤ 1`. -/
theorem midpoint_bound (P a h i : ℕ) (hc : 0 < h → 2 * a + h = 2 * i + 1) :
    h * prize P i ≤ budget P (a + h) - budget P a ∧
    (h * prize P i = budget P (a + h) - budget P a → h ≤ 1) := by
  unfold budget
  rw [sum_range_add, Nat.add_sub_cancel_left]
  let f j := prize P (a + j)
  have hp (j : ℕ) (hj : j ∈ range h) :
      2 * prize P i ≤ f j + f (h - 1 - j) ∧
      (2 * prize P i = f j + f (h - 1 - j) → a + j = i) := by
    have := mem_range.mp hj
    exact pair_bound P _ _ _ (by have := hc (by omega); omega)
  have hl := fun j hj => (hp j hj).1
  have he : (∑ _j ∈ range h, 2 * prize P i) = 2 * (h * prize P i) := by
    simp [mul_left_comm]
  have hr : (∑ j ∈ range h, (f j + f (h - 1 - j))) = 2 * ∑ j ∈ range h, f j := by
    rw [sum_add_distrib, sum_range_reflect, two_mul]
  change h * prize P i ≤ ∑ j ∈ range h, f j ∧ _
  constructor
  · have hs := sum_le_sum hl
    rw [he, hr] at hs
    omega
  · intro heq
    change h * prize P i = ∑ j ∈ range h, f j at heq
    by_contra! hlt
    have h0 := mem_range.mpr (show 0 < h by omega)
    have hs := (sum_eq_sum_iff_of_le hl).mp (by rw [he, hr, heq])
    have := (hp 0 h0).2 (hs 0 h0)
    have := hc (by omega)
    omega

/-- For ordered pauses within `P` slots, if each nonempty pause is centered at its cut
and the total reward reaches the full budget, each cut takes its own single slot. -/
theorem Pauses.singletons (h : Pauses P u v)
    (hc : ∀ i < P, u i < v i → u i + v i = 2 * i + 1)
    (hr : budget P P ≤ ∑ i ∈ range P, (v i - u i) * prize P i) :
    ∀ i < P, u i = i ∧ v i = i + 1 := by
  have hm : Monotone (budget P) := by
    intro a b hab
    exact sum_le_sum_of_subset (range_mono hab)
  have hp (i : ℕ) (hi : i ∈ range P) :
      (v i - u i) * prize P i ≤ budget P (v i) - budget P (u i) ∧
      ((v i - u i) * prize P i = budget P (v i) - budget P (u i) → v i - u i ≤ 1) := by
    have hi' := mem_range.mp hi
    have hl := h.le i hi'
    have ht := midpoint_bound P (u i) (v i - u i) i (fun hpos => by
      have := hc i hi' (by omega)
      omega)
    rwa [Nat.add_sub_of_le hl] at ht
  have hl := fun i hi => (hp i hi).1
  have he := (sum_eq_sum_iff_of_le hl).mp
    (le_antisymm (sum_le_sum hl) ((h.total_le hm).trans hr))
  have hs (i : ℕ) (hi : i ∈ range P) : (v i - u i) * prize P i ≤ prize P i :=
    by simpa using Nat.mul_le_mul_right (prize P i) ((hp i hi).2 (he i hi))
  intro i hi
  have heq := (sum_eq_sum_iff_of_le hs).mp (le_antisymm (sum_le_sum hs) hr) i (mem_range.mpr hi)
  have hpos : 0 < prize P i := by unfold prize; positivity
  have hv : v i - u i = 1 := Nat.eq_of_mul_eq_mul_right hpos (by rwa [one_mul])
  have := hc i hi (by omega)
  omega

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
