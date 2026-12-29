/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SmallDNF.Transcript
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting recoverable sets of coordinates

A decoder is a relation. Bound its number of outputs for each word, rather than
serializing its nondeterministic choices. A skip consumes a whole group of gates.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.SmallDNF

open Finset

variable {n w k : ℕ}

private lemma geometric (a r : ℕ) :
    2 * (∑ i ∈ range r, a ^ (i + 1) * (4 * a) ^ (r - (i + 1))) ≤ (4 * a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, zero_add, pow_one]
    simp_rw [pow_succ' a (_ + 1), mul_assoc, ← mul_sum]
    rw [pow_succ]
    have hh := Nat.mul_le_mul_left a ih
    rw [← mul_assoc a 2, mul_comm a 2, mul_assoc] at hh
    rw [show (4 * a) ^ r * (4 * a) = 4 * (a * (4 * a) ^ r) by ring]
    omega

/-- All coordinate sets of a specified size that can be decoded at a word. -/
noncomputable def outputs (D : (Fin n → Bool) → Finset (Fin n) → Prop) (q : ℕ)
    (y : Fin n → Bool) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun A => #A = q ∧ D y A

/-- A coordinate set `A` occurs among the outputs at `y` of size `q` exactly when `#A = q`
and the decoder relation `D y A` holds. -/
@[simp] lemma mem_outputs {D : (Fin n → Bool) → Finset (Fin n) → Prop} {q : ℕ}
    {y : Fin n → Bool} {A : Finset (Fin n)} : A ∈ outputs D q y ↔ #A = q ∧ D y A := by
  classical
  simp [outputs]

private lemma zero_outputs (D : (Fin n → Bool) → Finset (Fin n) → Prop) (y : Fin n → Bool) :
    #(outputs D 0 y) ≤ 1 := by
  apply card_le_one.mpr
  simp only [mem_outputs, card_eq_zero]
  rintro _ ⟨rfl, _⟩ _ ⟨rfl, _⟩
  rfl

private def joins (X : Finset (Finset (Fin n))) (y : Fin n → Bool)
    (Y : (Fin n → Bool) → Finset (Finset (Fin n))) :=
  X.biUnion fun J => (cube J y).biUnion fun z => (Y z).image fun A => J ∪ A

private lemma card_joins {X : Finset (Finset (Fin n))} {y : Fin n → Bool}
    {Y : (Fin n → Bool) → Finset (Finset (Fin n))} {a b j : ℕ}
    (hX : #X ≤ a) (hx : ∀ J ∈ X, #J = j) (hY : ∀ z, #(Y z) ≤ b) :
    #(joins X y Y) ≤ a * (2 ^ j * b) := by
  apply le_trans _ (Nat.mul_le_mul_right _ hX)
  apply card_biUnion_le_card_mul
  intro J hJ
  rw [← hx J hJ, ← card_cube J y]
  apply card_biUnion_le_card_mul
  exact fun z _ => card_image_le.trans (hY z)

private lemma mem_joins {X : Finset (Finset (Fin n))} {y z : Fin n → Bool}
    {Y : (Fin n → Bool) → Finset (Finset (Fin n))} {J A : Finset (Fin n)}
    (hj : J ∈ X) (hz : z ∈ cube J y) (ha : A ∈ Y z) : J ∪ A ∈ joins X y Y :=
  mem_biUnion.mpr ⟨J, hj, mem_biUnion.mpr ⟨z, hz, mem_image.mpr ⟨A, ha, rfl⟩⟩⟩

/-- If `read` returns at most `w` positions on every word, each word decodes to at most
`(8 * w) ^ q` distinct batches of size `q`. -/
theorem card_batch (read : (Fin n → Bool) → Finset (Fin n))
    (hw : ∀ y, #(read y) ≤ w) (q : ℕ) (y : Fin n → Bool) :
    #(outputs (Batch read) q y) ≤ (8 * w) ^ q := by
  cases q with
  | zero => simpa using zero_outputs (Batch read) y
  | succ r =>
    let pieces (i : ℕ) := joins ((read y).powersetCard (i + 1)) y
      (outputs (Batch read) (r - i))
    have sub : outputs (Batch read) (r + 1) y ⊆ (range (r + 1)).biUnion pieces := by
      intro A hA
      obtain ⟨hA, h⟩ := mem_outputs.mp hA
      cases h with
      | nil => simp at hA
      | @cons _ z J B hn hj hz hb hd =>
        rw [card_union_of_disjoint hd] at hA
        have := card_pos.mpr hn
        refine mem_biUnion.mpr ⟨#J - 1, mem_range.mpr (by omega), ?_⟩
        apply mem_joins (y := y) (z := z) (mem_powersetCard.mpr ⟨hj, by omega⟩) hz
        exact mem_outputs.mpr ⟨by omega, hb⟩
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    have hg := geometric (2 * w) (r + 1)
    rw [show 4 * (2 * w) = 8 * w by ring] at hg
    apply le_trans _ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hg)
    apply sum_le_sum
    intro i hi
    have hir := mem_range.mp hi
    have hread : #((read y).powersetCard (i + 1)) ≤ w ^ (i + 1) := by
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hw _) _)
    have ih (z) := card_batch read hw (r - i) z
    unfold pieces
    apply (card_joins hread (fun _ hm => (mem_powersetCard.mp hm).2) ih).trans
    rw [mul_pow 2 w, Nat.add_sub_add_right, ← mul_assoc, mul_comm (w ^ _)]
termination_by q
decreasing_by omega

/-- A path may return the empty set at any group count. With `h + 1` groups it may skip
to `h` groups or choose one of `2 ^ k` readers at group `h`, decode a batch `J` of more
than `k` positions, change only the bits in `J` and continue with `h + 1` groups. The
result joins `J` to the remaining output, which must be disjoint from `J`. -/
inductive Path (read : ℕ → Fin (2 ^ k) → (Fin n → Bool) → Finset (Fin n)) :
    ℕ → (Fin n → Bool) → Finset (Fin n) → Prop where
  | nil (h y) : Path read h y ∅
  | skip {h y A} : Path read h y A → Path read (h + 1) y A
  | hit {h y z J A} (i) : k < #J → Batch (read h i) y J → z ∈ cube J y →
      Path read (h + 1) z A → Disjoint J A → Path read (h + 1) y (J ∪ A)

/-- If every reader in every group returns at most `w` coordinates on each word, paths
starting with `h` groups at any word `y` yield at most `2 ^ h * (128 * w) ^ q` distinct
coordinate sets of size `q`. -/
theorem card_path (read : ℕ → Fin (2 ^ k) → (Fin n → Bool) → Finset (Fin n))
    (hw : ∀ h i y, #(read h i y) ≤ w) (h q : ℕ) (y : Fin n → Bool) :
    #(outputs (Path read h) q y) ≤ 2 ^ h * (128 * w) ^ q := by
  cases q with
  | zero =>
    rw [pow_zero, mul_one]
    exact (zero_outputs _ _).trans (Nat.one_le_two_pow)
  | succ r =>
    cases h with
    | zero =>
      have he : outputs (Path read 0) (r + 1) y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A hA
        obtain ⟨hA, h⟩ := mem_outputs.mp hA
        cases h
        simp at hA
      simp [he]
    | succ h =>
      let gates (i : ℕ) := (univ : Finset (Fin (2 ^ k))).filter fun _ => k < i + 1
      let pieces (i : ℕ) := (gates i).biUnion fun t =>
        joins (outputs (Batch (read h t)) (i + 1) y) y (outputs (Path read (h + 1)) (r - i))
      have sub : outputs (Path read (h + 1)) (r + 1) y ⊆
          outputs (Path read h) (r + 1) y ∪ (range (r + 1)).biUnion pieces := by
        intro A hA
        obtain ⟨hA, hpath⟩ := mem_outputs.mp hA
        cases hpath with
        | nil => simp at hA
        | skip hb => exact mem_union_left _ (mem_outputs.mpr ⟨hA, hb⟩)
        | @hit _ _ z J B t hj hb hz hp hd =>
          rw [card_union_of_disjoint hd] at hA
          apply mem_union_right
          refine mem_biUnion.mpr ⟨#J - 1, mem_range.mpr (by omega), ?_⟩
          refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩, ?_⟩
          exact mem_joins (mem_outputs.mpr ⟨by omega, hb⟩) hz (mem_outputs.mpr ⟨by omega, hp⟩)
      have bound (i) (hi : i ∈ range (r + 1)) :
          #(pieces i) ≤ 2 ^ (h + 1) * ((32 * w) ^ (i + 1) * (128 * w) ^ (r - i)) := by
        have H : #(gates i) ≤ 2 ^ (i + 1) := by
          by_cases hn : k < i + 1
          · apply (card_le_univ _).trans
            rw [Fintype.card_fin]
            exact Nat.pow_le_pow_right (by decide) hn.le
          · simp [gates, hn]
        have ih (z) := card_path read hw (h + 1) (r - i) z
        have hc (t : Fin (2 ^ k)) := card_joins (y := y)
          (card_batch (read h t) (hw h t) (i + 1) y) (j := i + 1)
          (fun _ hm => (mem_outputs.mp hm).1) ih
        apply (card_biUnion_le_card_mul _ _ _ (fun t _ => hc t)).trans
        apply (Nat.mul_le_mul_right _ H).trans
        rw [show 32 * w = 2 * (8 * w) * 2 by ring, mul_pow (2 * (8 * w)) 2,
          mul_pow 2 (8 * w)]
        exact le_of_eq (by ring)
      have hg := geometric (32 * w) (r + 1)
      rw [show 4 * (32 * w) = 128 * w by ring] at hg
      have hs := sum_le_sum bound
      rw [← mul_sum] at hs
      simp only [Nat.add_sub_add_right] at hg
      have hu := card_biUnion_le.trans hs
      have he := Nat.mul_le_mul_left (2 ^ h) hg
      rw [pow_succ 2] at hu ⊢
      apply (card_le_card sub).trans
      apply (card_union_le _ _).trans
      have ih := card_path read hw h (r + 1) y
      rw [mul_assoc] at hu
      rw [mul_right_comm, mul_two]
      exact Nat.add_le_add ih (hu.trans he)
termination_by (q, h)
decreasing_by all_goals omega

end Cslib.Complexity.Classes.SmallDNF
