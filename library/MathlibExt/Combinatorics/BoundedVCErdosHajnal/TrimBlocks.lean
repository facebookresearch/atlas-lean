/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.RectangleErrors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Trimming weakly pure rectangles

For a sequence of equal blocks whose cross rectangles have a small minority color, deleting
at most half of each block makes the minority sparse at every vertex in both directions.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Mutual purity at scale `1/k`: the same color has at most a `1/k` fraction of exceptions
at each vertex toward the opposite block, in either direction. -/
@[expose] public def ReciprocalPure {V : Type*} (R : V → V → Bool) (k : ℕ)
    (A B : Finset V) : Prop :=
  ∃ c : Bool, (∀ x ∈ A, k * (B.filter fun y => R x y ≠ c).card ≤ B.card) ∧
    ∀ y ∈ B, k * (A.filter fun x => R y x ≠ c).card ≤ A.card

private def badRows {V : Type*} (R : V → V → Bool) (k w : ℕ) (c : Bool) (A B : Finset V) :=
  A.filter fun x => w < 2 * k * (B.filter fun y => R x y ≠ c).card

private theorem badRows_bound {V : Type*} (R : V → V → Bool) {k w : ℕ} (hw : 0 < w)
    {c : Bool} {A B : Finset V} (h : 4 * k ^ 2 * errors R c A B ≤ w * w) :
    2 * k * (badRows R k w c A B).card ≤ w := by
  let D := badRows R k w c A B
  have e : D.card * w ≤ 2 * k * errors R c A B := calc
    _ = ∑ _x ∈ D, w := by simp
    _ ≤ ∑ x ∈ D, 2 * k * (B.filter fun y => R x y ≠ c).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ A, 2 * k * (B.filter fun y => R x y ≠ c).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by simp)
    _ = _ := (mul_sum ..).symm
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    _ = 2 * k * (D.card * w) := by ring
    _ ≤ 2 * k * (2 * k * errors R c A B) := Nat.mul_le_mul_left _ e
    _ = 4 * k ^ 2 * errors R c A B := by ring
    _ ≤ _ := h

/-- For `k` blocks of size `w > 0` in a symmetric relation, if every distinct rectangle has a
color with at most `w²/(4k²)` errors, all blocks can be shrunk to size `⌈w/2⌉` so that every
pair is mutually pure at scale `1/k`. -/
public theorem trim_blocks {V : Type*} (R : V → V → Bool) (hsym : ∀ x y, R x y = R y x)
    (C : Finset (Finset V)) {k w : ℕ} (hC : C.card = k) (hw : 0 < w)
    (hc : ∀ A ∈ C, A.card = w) (hweak : ∀ A ∈ C, ∀ B ∈ C, A ≠ B →
      ∃ c, 4 * k ^ 2 * errors R c A B ≤ w * w) :
    ∃ P : (A : C) → Finset V, (∀ A, P A ⊆ A ∧ (P A).card = (w + 1) / 2) ∧
      ∀ A B, A ≠ B → ReciprocalPure R k (P A) (P B) := by
  classical
  let col (A B : Finset V) := decide (¬ 4 * k ^ 2 * errors R false A B ≤ w * w)
  have sym (A B) : col A B = col B A := by simp only [col, errors_comm hsym false A B]
  have bound (A B) (ha : A ∈ C) (hb : B ∈ C) (ne : A ≠ B) :
      4 * k ^ 2 * errors R (col A B) A B ≤ w * w := by
    obtain ⟨c, h⟩ := hweak _ ha _ hb ne
    by_cases e : 4 * k ^ 2 * errors R false A B ≤ w * w
    · have e' : col A B = false := decide_eq_false (not_not.mpr e)
      rwa [e']
    · have e' : col A B = true := decide_eq_true e
      rw [e']
      cases c <;> first | exact h | contradiction
  let bad A B := badRows R k w (col A B) A B
  let drop A := (C.erase A).biUnion (bad A)
  have pick (A : C) : ∃ U ⊆ (A.val \ drop A), U.card = (w + 1) / 2 := by
    have few : 2 * (drop A.val).card ≤ w := by
      have h : 2 * k * (drop A.val).card ≤ k * w := calc
        _ ≤ 2 * k * ∑ B ∈ C.erase A.val, (bad A B).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ B ∈ C.erase A.val, 2 * k * (bad A B).card := mul_sum ..
        _ ≤ ∑ _B ∈ C.erase A.val, w := sum_le_sum fun B hB =>
          badRows_bound R hw (bound _ _ A.property (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm)
        _ ≤ _ := by simp [card_erase_of_mem A.property, hC, Nat.mul_le_mul_right w (Nat.sub_le k 1)]
      rw [mul_comm 2 k, mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (hC ▸ card_pos.mpr ⟨A, A.property⟩)
    apply exists_subset_card_eq
    have hs := le_card_sdiff (drop A.val) A.val
    rw [hc _ A.property] at hs
    omega
  choose P hp hnum using pick
  have sub (A : C) := (hp A).trans sdiff_subset
  have rows (A B : C) (ne : A ≠ B) (x) (hx : x ∈ P A) :
      k * ((P B).filter fun y => R x y ≠ col A B).card ≤ (P B).card := by
    have hnot : x ∉ bad A.val B.val := fun h => (mem_sdiff.mp (hp A hx)).2 (mem_biUnion.mpr
      ⟨B, mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm), B.property⟩, h⟩)
    have le : 2 * k * (B.val.filter fun y => R x y ≠ col A B).card ≤ w :=
      le_of_not_gt fun hh => hnot (mem_filter.mpr ⟨sub A hx, hh⟩)
    have le' := Nat.mul_le_mul_left (2 * k) (card_le_card
      (filter_subset_filter (fun y => R x y ≠ col A B) (sub B)))
    have hh := le'.trans le
    rw [Nat.mul_assoc] at hh
    rw [hnum]
    omega
  exact ⟨P, fun A => ⟨sub A, hnum A⟩, fun A B ne => ⟨col A B, rows A B ne,
    by rw [sym A B]; exact rows B A ne.symm⟩⟩

end MathlibExt.Combinatorics.PureBlocks
