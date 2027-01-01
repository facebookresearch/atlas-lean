/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The Chermak–Delgado index bound

A finite group with an abelian subgroup of index $n$ has a characteristic abelian subgroup
of index at most $n^2$.
-/

namespace Subgroup

variable {G : Type*} [Group G] [Finite G]

private noncomputable def cdMeasure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card (centralizer (H : Set G))

private lemma card_mul_card_le_card_inf_mul_card_sup (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K) := by
  have h : H.relIndex K ≤ H.relIndex (H ⊔ K) :=
    relIndex_le_of_le_right le_sup_right (by rw [relIndex]; exact index_ne_zero_of_finite)
  rw [← H.relIndex_mul_card K, ← H.relIndex_mul_card (H ⊔ K),
    inf_of_le_left (show H ≤ H ⊔ K from le_sup_left)]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    Nat.mul_le_mul_right (Nat.card H * Nat.card ↥(H ⊓ K)) h

private lemma cdMeasure_mul_le (H K : Subgroup G) :
    cdMeasure H * cdMeasure K ≤ cdMeasure (H ⊓ K) * cdMeasure (H ⊔ K) := by
  let C : Subgroup G → Subgroup G := fun L => centralizer L
  -- Centralizing a join amounts to centralizing both subgroups.
  have hi : C H ⊓ C K ≤ C (H ⊔ K) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right))
  have hs : C H ⊔ C K ≤ C (H ⊓ K) :=
    sup_le (centralizer_le (show H ⊓ K ≤ H from inf_le_left))
      (centralizer_le (show H ⊓ K ≤ K from inf_le_right))
  have hc := (card_mul_card_le_card_inf_mul_card_sup (C H) (C K)).trans
    (Nat.mul_le_mul (card_le_of_le hi) (card_le_of_le hs))
  simpa only [cdMeasure, C, mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul (card_mul_card_le_card_inf_mul_card_sup H K) hc

private lemma exists_least_cdMeasure_maximizer (G : Type*) [Group G] [Finite G] :
    ∃ B : Subgroup G, (∀ K : Subgroup G, cdMeasure K ≤ cdMeasure B) ∧
      ∀ K : Subgroup G, cdMeasure B ≤ cdMeasure K → B ≤ K := by
  let : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let S := {H : Subgroup G | ∀ K : Subgroup G, cdMeasure K ≤ cdMeasure H}
  have hS : S.Nonempty := by
    obtain ⟨H, _, hH⟩ := Set.exists_max_image (Set.univ : Set (Subgroup G)) cdMeasure
      (Set.toFinite _) Set.univ_nonempty
    exact ⟨H, fun K => hH K (Set.mem_univ K)⟩
  obtain ⟨B, hB, hmin⟩ := S.exists_min_image (fun H => Nat.card H) (Set.toFinite _) hS
  refine ⟨B, hB, ?_⟩
  intro K hK
  -- Intersecting two maximizers gives another maximizer.
  have hpos : 0 < cdMeasure B := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hi : cdMeasure B ≤ cdMeasure (B ⊓ K) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      cdMeasure B * cdMeasure B ≤ cdMeasure B * cdMeasure K := Nat.mul_le_mul_left _ hK
      _ ≤ cdMeasure (B ⊓ K) * cdMeasure (B ⊔ K) := cdMeasure_mul_le B K
      _ ≤ cdMeasure (B ⊓ K) * cdMeasure B := Nat.mul_le_mul_left _ (hB _)
  have hmem : B ⊓ K ∈ S := fun L => (hB L).trans hi
  exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (hmin _ hmem))

/-- **The Chermak–Delgado index bound.** Let $G$ be a finite group and $A$ an abelian
subgroup of $G$. There is an abelian subgroup $B$ of $G$ fixed setwise by every automorphism
of $G$ such that $[G:B] \le [G:A]^2$, where $[G:H]$ denotes the number of left cosets of
$H$ in $G$. The trivial group and the cases $A=1$ and $A=G$ are included.

Sources:
- [I. Martin Isaacs, *Finite Group Theory*, American Mathematical Society (2008),
  Graduate Studies in Mathematics 92][isaacs2008finitegroups].
- [A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proceedings of the
  American Mathematical Society 107 (1989), 907–914][chermakdelgado1989measuring]. -/
public theorem exists_characteristic_isMulCommutative_index_le_sq (A : Subgroup G)
    [IsMulCommutative A] :
    ∃ B : Subgroup G, B.Characteristic ∧ IsMulCommutative B ∧ B.index ≤ A.index ^ 2 := by
  obtain ⟨B, hmax, hleast⟩ := exists_least_cdMeasure_maximizer G
  refine ⟨B, characteristic_iff_le_map.mpr fun e => hleast _ ?_,
    le_centralizer_iff_isMulCommutative.mp (hleast _ ?_), ?_⟩
  · -- An automorphism carries the centralizer into the centralizer of the image.
    have h := card_le_of_le (map_centralizer_le_centralizer_image B e.toMonoidHom)
    have hinj : Function.Injective e.toMonoidHom := e.injective
    rw [card_map_of_injective hinj] at h
    unfold cdMeasure
    rw [card_map_of_injective hinj]
    exact Nat.mul_le_mul_left _ h
  · -- The centralizer also maximizes the measure, since the double centralizer contains B.
    unfold cdMeasure
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_of_le (le_centralizer_iff.mpr le_rfl))
  · have hcard : Nat.card A ^ 2 ≤ Nat.card B * Nat.card G := calc
      Nat.card A ^ 2 ≤ cdMeasure A := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (card_le_of_le A.le_centralizer)
      _ ≤ cdMeasure B := hmax A
      _ ≤ Nat.card B * Nat.card G := Nat.mul_le_mul_left _ (card_le_card_group _)
    apply Nat.le_of_mul_le_mul_left (c := Nat.card B * Nat.card G) _
      (Nat.mul_pos Nat.card_pos Nat.card_pos)
    calc
      Nat.card B * Nat.card G * B.index = Nat.card G ^ 2 := by
        rw [mul_right_comm, card_mul_index, sq]
      _ = (Nat.card A * A.index) ^ 2 := by rw [card_mul_index]
      _ ≤ Nat.card B * Nat.card G * A.index ^ 2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ hcard

end Subgroup
