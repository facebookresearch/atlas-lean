/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.TrimBlocks
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Extracting mutually pure blocks from row errors

Partition into equal blocks contained in label classes. For a fixed block, summing its error
counts toward the other blocks bounds the number of unsuitable partners. Selection followed by
simultaneous trimming gives a blockade of a prescribed length.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem row_errors {V L : Type*} {R : V → V → Bool}
    {f : V → L} {p : L → L → Bool} {C : Finset (Finset V)} {w D : ℕ}
    (hd : (C : Set (Finset V)).PairwiseDisjoint id) (hc : ∀ A ∈ C, A.card = w)
    (color : Finset V → L) (hf : ∀ A ∈ C, ∀ x ∈ A, f x = color A)
    (E : V → Finset V) (he : ∀ x, (E x).card ≤ D) (hr : ∀ x y, y ∉ E x → R x y = p (f x) (f y))
    (A : Finset V) (ha : A ∈ C) : ∑ B ∈ C, errors R (p (color A) (color B)) A B ≤ w * D := by
  classical
  unfold errors
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ A, ∑ B ∈ C, (B ∩ E x).card := by
      refine sum_le_sum fun x hx => sum_le_sum fun B hB => card_le_card ?_
      intro y hy
      obtain ⟨hy, hm⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨hy, by
        by_contra hn
        exact hm (by simpa only [hf A ha x hx, hf B hB y hy] using hr x y hn)⟩
    _ ≤ ∑ _x ∈ A, D := sum_le_sum fun x _ => (sum_inter_card_le _ hd _).trans (he x)
    _ = _ := by simp [hc A ha]

private theorem weak_selection {V : Type*} (R : V → V → Bool) (hsym : ∀ x y, R x y = R y x)
    (C : Finset (Finset V)) (p : Finset V → Finset V → Bool) {b k w D : ℕ} (hw : 0 < w)
    (hK : k * (b + 1) ≤ C.card) (hD : 4 * k ^ 2 * D ≤ b * w)
    (he : ∀ A ∈ C, ∑ B ∈ C, errors R (p A B) A B ≤ w * D) :
    ∃ J ⊆ C, J.card = k ∧ ∀ A ∈ J, ∀ B ∈ J, A ≠ B → ∃ c,
      4 * k ^ 2 * errors R c A B ≤ w * w := by
  classical
  let bad A := C.filter fun B => w * w < 4 * k ^ 2 * errors R (p A B) A B
  have few (A) (ha : A ∈ C) : (bad A).card ≤ b := by
    have hu : (bad A).card * (w * w) ≤ 4 * k ^ 2 * (w * D) := calc
      _ = ∑ _B ∈ bad A, w * w := by simp
      _ ≤ ∑ B ∈ bad A, 4 * k ^ 2 * errors R (p A B) A B :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ ∑ B ∈ C, 4 * k ^ 2 * errors R (p A B) A B :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by simp)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (he A ha)
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hw hw)
    exact hu.trans (by nlinarith [Nat.mul_le_mul_right w hD])
  obtain ⟨J, hJ, hnum, ha⟩ := select_pairs C bad k b hK fun A hA =>
    (card_le_card inter_subset_left).trans (few A hA)
  refine ⟨J, hJ, hnum, fun A hA B hB ne => ?_⟩
  rcases ha _ hA _ hB ne with h | h
  · exact ⟨p A B, le_of_not_gt fun e => h (mem_filter.mpr ⟨hJ hB, e⟩)⟩
  · refine ⟨p B A, ?_⟩
    rw [errors_comm hsym _ A B]
    exact le_of_not_gt fun e => h (mem_filter.mpr ⟨hJ hA, e⟩)

/-- A Boolean symmetric relation with a finite label model having at most `D` mistakes in each
row has `k` disjoint, mutually `1/k`-pure blocks of size `⌈w/2⌉` whenever the ground set fits
`k(b+1)` candidate `w`-blocks after the label remainders and `4k²D ≤ bw`. -/
public theorem blockade_of_row_errors {V L : Type*} [Fintype V] [DecidableEq L] [Nonempty L]
    (R : V → V → Bool) (hsym : ∀ x y, R x y = R y x) (f : V → L) (p : L → L → Bool)
    {k b w D : ℕ} (hw : 0 < w) (hsize : (k * (b + 1) + (univ.image f).card) * w ≤ Fintype.card V)
    (hD : 4 * k ^ 2 * D ≤ b * w) (E : V → Finset V) (he : ∀ x, (E x).card ≤ D)
    (hr : ∀ x y, y ∉ E x → R x y = p (f x) (f y)) :
    ∃ B : Fin k → Finset V, (∀ i, (B i).card = (w + 1) / 2) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → ReciprocalPure R k (B i) (B j) := by
  classical
  obtain ⟨C, hcard, hd, hc⟩ := equal_chunks f (k * (b + 1)) _ w hw univ le_rfl
    (by simpa using hsize)
  choose l hl using fun A : C => (hc A A.property).2.2
  let color (A : Finset V) := if h : A ∈ C then l ⟨A, h⟩ else Classical.choice ‹Nonempty L›
  have eh (A) (ha : A ∈ C) := row_errors (f := f) hd (fun S h => (hc S h).2.1) color
    (fun S h v hv => by simpa [color, h] using hl ⟨S, h⟩ v hv) E he hr A ha
  obtain ⟨J, hJ, hnum, hweak⟩ := weak_selection R hsym C _ hw hcard.ge hD eh
  obtain ⟨P, hp, hpur⟩ := trim_blocks R hsym J hnum hw (fun S h => (hc S (hJ h)).2.1) hweak
  let e := (Fintype.equivFinOfCardEq (α := J) (by simpa using hnum)).symm
  refine ⟨fun i => P (e i), fun i => (hp (e i)).2, fun i j ne => ?_,
    fun i j ne => hpur _ _ (e.injective.ne ne)⟩
  exact (hd (hJ (e i).property) (hJ (e j).property)
    (fun heq => ne (e.injective (Subtype.ext heq)))).mono (hp _).1 (hp _).1

end MathlibExt.Combinatorics.PureBlocks
