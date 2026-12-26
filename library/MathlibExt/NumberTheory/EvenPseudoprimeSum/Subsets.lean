/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallBlocks
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A bound by weighted sublists

Split the products according to whether a representation skipping the
first entry is available. Every other product uses the first entry.
The two cases are disjoint even if sublists representing a product
are not unique. At depth zero a further inclusion permits the empty
completion, so the divisor carried to the next step can be set to one.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace Small

open Finset

variable {l : List (ℕ × ℕ)} {x m d k p e : ℕ}

/-- The integer `x > 1` is `m` times the product of the first
coordinates in a sublist. Both `d` and every second coordinate in
that sublist divide `2x - 1`. -/
def Fits (l : List (ℕ × ℕ)) (m d x : ℕ) : Prop :=
  1 < x ∧ d ∣ 2 * x - 1 ∧ ∃ r, r.Sublist l ∧ x = m * denominator r ∧
    ∀ q ∈ r, q.2 ∣ 2 * x - 1

private theorem den_le (l : List (ℕ × ℕ)) : denominator l ≤ completions l := by
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    exact Nat.mul_le_mul (Nat.le_succ q.1) ih

private theorem step_weight (hm : 0 < m) (hp : 1 < p) (d e k : ℕ) (l : List (ℕ × ℕ)) :
    weight ((p, e) :: l) m d k = p * weight l m d k +
      weight l (m * p) (if k = 0 then 1 else Nat.lcm d e) (k - 1) := by
  cases k with
  | succ k => simp [weight]
  | zero =>
    have hmp : 1 < m * p := hp.trans_le (Nat.le_mul_of_pos_left _ hm)
    have he : completions ((p, e) :: l) = (p + 1) * completions l := rfl
    have hd : denominator ((p, e) :: l) = p * denominator l := rfl
    simp only [weight, he, hd, Nat.zero_sub, ↓reduceIte, hmp, one_dvd, and_self]
    split
    · rw [add_mul, one_mul]
    have := Nat.mul_le_mul_left p (den_le l)
    rw [add_mul, one_mul, Nat.mul_sub]
    omega

private theorem fits_tail (h : Fits ((p, e) :: l) m d x) (hn : ¬ Fits l m d x) (k : ℕ) :
    Fits l (m * p) (if k = 0 then 1 else Nat.lcm d e) x := by
  obtain ⟨hx, hd, r, hr, he, hq⟩ := h
  rcases List.sublist_cons_iff.mp hr with hs | ⟨s, rfl, hs⟩
  · exact (hn ⟨hx, hd, r, hs, he, hq⟩).elim
  refine ⟨hx, ?_, s, hs, ?_, fun q h' => hq q (List.mem_cons_of_mem _ h')⟩
  · split
    · exact one_dvd _
    exact Nat.lcm_dvd hd (hq _ List.mem_cons_self)
  rw [Nat.mul_assoc]
  exact he

private theorem fits_nil (h : Fits [] m d x) : x = m ∧ 1 < x ∧ d ∣ 2 * x - 1 := by
  obtain ⟨hx, hd, r, hr, he, _⟩ := h
  obtain rfl := List.sublist_nil.mp hr
  exact ⟨by simpa [denominator] using he, hx, hd⟩

/-- For a list with all first coordinates above one and a positive
starting product, the cleared weight covers every finite set of
products satisfying the sublist constraints, at every depth. -/
theorem weight_bound (hl : ∀ q ∈ l, 1 < q.1) (hm : 0 < m)
    (s : Finset ℕ) (hs : ∀ x ∈ s, Fits l m d x) (k : ℕ) :
    (m : ℝ) * denominator l * ∑ x ∈ s, (1 : ℝ) / x ≤ weight l m d k := by
  classical
  induction l generalizing m d s k with
  | nil =>
    obtain he | ⟨y, hy⟩ := s.eq_empty_or_nonempty
    · simp [he]
    obtain ⟨rfl, h₁, h₂⟩ := fits_nil (hs y hy)
    have he : s = {y} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => (fits_nil (hs z hz)).1, fun e => e.symm ▸ hy⟩
    have hp : (y : ℝ) ≠ 0 := by positivity
    cases k <;> simp [he, weight, completions, denominator, h₁, h₂, hp]
  | cons q l ih =>
    obtain ⟨p, e⟩ := q
    have hp : 1 < p := hl _ List.mem_cons_self
    have ht : ∀ q ∈ l, 1 < q.1 := fun q hq => hl _ (List.mem_cons_of_mem _ hq)
    let a := s.filter (Fits l m d)
    let b := s.filter fun x => ¬ Fits l m d x
    have ha := ih ht hm a (fun _ hx => (mem_filter.mp hx).2) k
    have hb := ih ht (Nat.mul_pos hm (by omega : 0 < p)) b (fun x hx =>
      fits_tail (hs x (mem_filter.mp hx).1) (mem_filter.mp hx).2 k) (k - 1)
    have he : denominator ((p, e) :: l) = p * denominator l := rfl
    rw [step_weight hm hp, Nat.cast_add, Nat.cast_mul, he, Nat.cast_mul,
      ← sum_filter_add_sum_filter_not s (Fits l m d), mul_add]
    rw [Nat.cast_mul] at hb
    apply add_le_add
    · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p))
    exact (le_of_eq (by ring)).trans hb

end Small

end MathlibExt.NumberTheory.EvenPseudoprimeSum
