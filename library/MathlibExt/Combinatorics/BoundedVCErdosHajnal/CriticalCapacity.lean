/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacity obstructions to sparsification outcomes

A set critical for a power bound on capacity cannot contain many sufficiently wide joined
blocks. A sufficiently restricted large set, on the other hand, already has a large homogeneous
subset by a greedy selection.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem small_block {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {S : Finset V} {c : Bool} (L : List (Finset V)) (hl : L.Pairwise (Joined R c))
    (sub : ∀ A ∈ L, A ⊆ S) (hn : 0 < L.length) :
    ∃ A ∈ L, L.length * capacity R A ≤ capacity R S := by
  by_contra! contra
  let p := capacity R S
  let s := L.length
  have bound (T : List (Finset V)) (h : ∀ A ∈ T, p < s * capacity R A) :
      T.length * (p + 1) ≤ s * (T.map (capacity R)).sum := by
    induction T with
    | nil => simp
    | cons A T ih =>
      have e := ih fun B hb => h B (List.mem_cons_of_mem A hb)
      have ha := h A (by simp)
      change (T.length + 1) * (p + 1) ≤ s * (capacity R A + (T.map (capacity R)).sum)
      rw [Nat.succ_mul T.length, Nat.mul_add s, Nat.add_comm (s * capacity R A)]
      exact Nat.add_le_add e ha
  have e := (bound L contra).trans (Nat.mul_le_mul_left _ (sum_capacity_le sym L hl sub))
  exact Nat.not_succ_le_self p (Nat.le_of_mul_le_mul_left e hn)

/-- A set whose capacity fails the power bound, while every proper subset satisfies it, has
no complete or anticomplete `s`-blockade of relative width `1/s^D` when `s ≥ 2` and the set
has positive capacity. -/
public theorem no_wide_join {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {S : Finset V} {D s : ℕ} (below : ∀ A ⊂ S, A.card ≤ capacity R A ^ D)
    (critical : capacity R S ^ D < S.card) (pos : 0 < capacity R S) (hs : 2 ≤ s)
    {c : Bool} (L : List (Finset V)) (len : L.length = s) (pairs : L.Pairwise (Joined R c))
    (wide : ∀ A ∈ L, A ⊆ S ∧ S.card ≤ A.card * s ^ D) : False := by
  obtain ⟨A, hA, small⟩ := small_block sym L pairs (fun A h => (wide A h).1) (by omega)
  rw [len] at small
  by_cases eq : A = S
  · rw [eq] at small
    have h : 2 * capacity R S ≤ capacity R S := (Nat.mul_le_mul_right _ hs).trans small
    omega
  have b := below A (ssubset_of_subset_of_ne (wide A hA).1 eq)
  apply critical.not_ge
  calc
    _ ≤ A.card * s ^ D := (wide A hA).2
    _ ≤ (capacity R A) ^ D * s ^ D := Nat.mul_le_mul_right _ b
    _ = (s * capacity R A) ^ D := by rw [mul_pow, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left small _

/-- A table restricted at denominator `q` on `S` has a homogeneous `r`-subset in the restricted
color whenever `2r ≤ q` and `2r ≤ |S|`. -/
public theorem hom_of_restricted {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {c : Bool} {q r : ℕ} {S : Finset V} (hr : Restricted R c q S) (hq : 2 * r ≤ q)
    (hs : 2 * r ≤ S.card) : ∃ U ⊆ S, U.card = r ∧ Hom R c U := by
  classical
  by_cases rp : r = 0
  · exact ⟨∅, empty_subset _, by simp [rp], by simp [Hom]⟩
  have qp : 0 < q := by omega
  let bad x := S.filter fun y => R x y ≠ c
  let b := S.card / q
  have sz : r * (b + 1) ≤ S.card := by
    have e := (Nat.mul_le_mul_right b hq).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_assoc] at e
    rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨U, hU, num, h⟩ := select_pairs S bad r b sz fun x hx =>
    (card_le_card inter_subset_left).trans ((Nat.le_div_iff_mul_le qp).mpr
      (by simpa [mul_comm] using hr x hx))
  refine ⟨U, hU, num, fun x hx y hy ne => ?_⟩
  rcases h x hx y hy ne with h | h
  · by_contra hn
    exact h (mem_filter.mpr ⟨hU hy, hn⟩)
  · rw [sym]
    by_contra hn
    exact h (mem_filter.mpr ⟨hU hx, hn⟩)

/-- A power bound on capacity implies a power bound on a single homogeneous set, with
exponent doubled. -/
public theorem hom_of_capacity_power {V : Type*} (R : V → V → Bool) {S : Finset V} {n D : ℕ}
    (hn : n ≤ capacity R S ^ D) : ∃ U ⊆ S, ∃ c, Hom R c U ∧ n ≤ U.card ^ (2 * D) := by
  have pick : ∃ c : Bool, capacity R S ≤ homNumber R c S ^ 2 := by
    rcases le_total (homNumber R false S) (homNumber R true S) with h | h
    · exact ⟨true, by simpa [capacity, pow_two] using Nat.mul_le_mul_right (homNumber R true S) h⟩
    · exact ⟨false, by simpa [capacity, pow_two] using Nat.mul_le_mul_left (homNumber R false S) h⟩
  obtain ⟨c, hc⟩ := pick
  obtain ⟨U, sub, hom, size⟩ := attain_homNumber R c S
  exact ⟨U, sub, c, hom, by rw [size, pow_mul]; exact hn.trans (Nat.pow_le_pow_left hc _)⟩

end MathlibExt.Combinatorics.PureBlocks
