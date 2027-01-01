/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.CommonNeighbors
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Charging pairs in newly heavy sets

Suppose distinct sets intersect in at most four elements. On a sample of
size `n`, any finite family of distinct traces of size at least `cutoff n`
has total size at most `2n`. When the cutoff decreases on a subsample,
the new exceptions can therefore be charged using the original cutoff.
-/

namespace MathlibExt.Geometry.MotionIncidences

variable {α : Type}

/-- The cutoff for a set of `n` objects is four times one more than its
integer square root. -/
@[expose] public def cutoff (n : ℕ) := 4 * (n.sqrt + 1)

/-- The squared cutoff for `n` objects is at least `16n`. -/
public theorem cutoff_square (n : ℕ) : 16 * n ≤ cutoff n ^ 2 := by
  unfold cutoff
  rw [mul_pow]
  exact Nat.mul_le_mul_left 16 (Nat.lt_succ_sqrt' n).le

/-- The trace of a set on a finite sample. -/
@[expose] public noncomputable def traceOn (S : Finset α) (U : Set α) : Finset α := by
  classical
  exact S.filter (· ∈ U)

/-- A family has overlap at most four if any finite subset of the
intersection of two distinct members has size at most four. -/
@[expose] public def OverlapFour (C : Set (Set α)) : Prop :=
  ∀ U ∈ C, ∀ W ∈ C, U ≠ W → ∀ T : Finset α, (∀ x ∈ T, x ∈ U ∧ x ∈ W) → T.card ≤ 4

/-- Every member of the family containing both objects meets the sample
in at most the cutoff number of objects. -/
@[expose] public def SparsePair (C : Set (Set α)) (S : Finset α) (a b : α) : Prop :=
  ∀ U ∈ C, a ∈ U → b ∈ U → (traceOn S U).card ≤ cutoff S.card

variable {C : Set (Set α)} {S T : Finset α} {U : Set α} {x : α}

/-- The trace contains precisely the sample elements that belong to the set. -/
public theorem mem_traceOn : x ∈ traceOn S U ↔ x ∈ S ∧ x ∈ U := by
  classical
  exact Finset.mem_filter

private theorem packing {n r B : ℕ} (hr : cutoff n * r ≤ B)
    (h : B ^ 2 ≤ n * (B + 4 * r ^ 2)) : B ≤ 2 * n := by
  have h₁ : 16 * n * r ^ 2 ≤ B ^ 2 := by
    refine (Nat.mul_le_mul_right _ (cutoff_square n)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hr _
  by_contra! hbad
  nlinarith only [h, h₁, Nat.mul_lt_mul_of_pos_right hbad (show 0 < B by omega)]

private theorem mass [DecidableEq α] (H : Finset (Finset α))
    (hs : ∀ A ∈ H, A ⊆ T ∧ cutoff T.card ≤ A.card)
    (hi : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 4) :
    ∑ A ∈ H, A.card ≤ 2 * T.card := by
  apply packing (r := H.card)
  · simpa [mul_comm] using (Finset.sum_le_sum (s := H) (f := fun _ => cutoff T.card)
      (g := fun A => A.card) fun A hA => (hs A hA).2)
  refine (incidence_square T H id (fun A hA => (hs A hA).1)).trans (Nat.mul_le_mul_left _ ?_)
  have hrow (A) (ha : A ∈ H) : ∑ B ∈ H, (A ∩ B).card ≤ A.card + 4 * H.card := by
    calc
      _ ≤ ∑ B ∈ H, ((if B = A then A.card else 0) + 4) := by
          apply Finset.sum_le_sum
          intro B hb
          by_cases e : A = B
          · subst B; simp
          · exact (hi A ha B hb e).trans (Nat.le_add_left _ _)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left ha,
                    Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm H.card]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, sq, mul_left_comm]

/-- For a family with overlap at most four and a subsample `T ⊆ S`, the
ordered pairs from `T` satisfying the cutoff on `S` but failing the cutoff
on `T` number at most twice the cutoff on `S` times the size of `T`. -/
public theorem newly_heavy (hC : OverlapFour C) (ht : T ⊆ S) :
    (pairs T (fun a b => SparsePair C S a b ∧ ¬SparsePair C T a b)).card ≤
      2 * T.card * cutoff S.card := by
  classical
  let H := T.powerset.filter fun A => cutoff T.card < A.card ∧ A.card ≤ cutoff S.card ∧
    ∃ U ∈ C, A = traceOn T U
  have hs (A) (ha : A ∈ H) : A ⊆ T ∧ cutoff T.card ≤ A.card :=
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1.le⟩
  have hi (A) (ha : A ∈ H) (B) (hb : B ∈ H) (hne : A ≠ B) : (A ∩ B).card ≤ 4 := by
    obtain ⟨U, hu, rfl⟩ := (Finset.mem_filter.mp ha).2.2.2
    obtain ⟨W, hw, rfl⟩ := (Finset.mem_filter.mp hb).2.2.2
    refine hC U hu W hw (mt (congrArg (traceOn T)) hne) _ ?_
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hx
    exact ⟨(mem_traceOn.mp ha).2, (mem_traceOn.mp hb).2⟩
  have hu : pairs T (fun a b => SparsePair C S a b ∧ ¬SparsePair C T a b) ⊆
      H.biUnion (fun A => A ×ˢ A) := by
    intro p hp
    obtain ⟨ha, hb, hgood, hbad⟩ := mem_pairs.mp hp
    unfold SparsePair at hbad
    push Not at hbad
    obtain ⟨U, hc, hx, hy, hh⟩ := hbad
    have h₁ : traceOn T U ⊆ T := fun _ h => (mem_traceOn.mp h).1
    have h₂ : traceOn T U ⊆ traceOn S U := fun _ h =>
      mem_traceOn.mpr ⟨ht (mem_traceOn.mp h).1, (mem_traceOn.mp h).2⟩
    have hm : traceOn T U ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h₁, hh,
      (Finset.card_le_card h₂).trans (hgood U hc hx hy), U, hc, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨_, hm, Finset.mem_product.mpr
      ⟨mem_traceOn.mpr ⟨ha, hx⟩, mem_traceOn.mpr ⟨hb, hy⟩⟩⟩
  refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (mass H hs hi))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun A ha => by
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (Finset.mem_filter.mp ha).2.2.1

end MathlibExt.Geometry.MotionIncidences
