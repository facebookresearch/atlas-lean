/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic edge sets and their endpoints

The same strict endpoint bound controls both the codegrees of a family of rings and the
way two of its members may meet. We keep only the unordered boundary edges, so a change
of starting vertex or direction never creates a second ring.
-/

open Finset Function

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {V : Type} [DecidableEq V] {L d : ℕ}

-- Abbreviate the endpoint union; MathlibExt cannot import PeriodicGraph.edgeVertexFinset.
/-- The finite set of vertices that occur in at least one unordered pair in `A`. -/
public abbrev ends (A : Finset (Sym2 V)) : Finset V := A.biUnion Sym2.toFinset

/-- The unordered pairs between consecutive entries of a cyclic array, including wraparound. -/
@[expose] public def boundary (f : Fin L → V) : Finset (Sym2 V) :=
  univ.image fun i => s(f i, f (finRotate L i))

/-- An edge set that is the boundary of an injective cyclic array of length `L ≥ 3`. -/
@[expose] public def IsRing (L : ℕ) (A : Finset (Sym2 V)) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Injective f ∧ boundary f = A

/-- The endpoints of the boundary of a cyclic array are its entries. -/
public theorem ends_boundary (f : Fin L → V) : ends (boundary f) = univ.image f := by
  ext x
  rw [ends, boundary, image_biUnion, mem_biUnion, mem_image]
  simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, .inl rfl⟩

private theorem closed (J : Finset (Fin L)) (hj : J.Nonempty)
    (hn : ∀ i ∈ J, finRotate L i ∈ J) : J = univ := by
  obtain ⟨i, hi⟩ := hj
  have := i.neZero
  have h (k : ℕ) : (finRotate L)^[k] i ∈ J := by
    induction k with
    | zero => exact hi
    | succ k ih => rw [iterate_succ_apply']; exact hn _ ih
  apply eq_univ_of_forall
  intro j
  have a := h (j - i).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at a
  exact a

omit [DecidableEq V] in
private theorem edge_inj (h : 3 ≤ L) {f : Fin L → V} (hf : Injective f) :
    Injective (fun i => s(f i, f (finRotate L i))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with he | he
  · exact hf he.1
  have hcl : ({i, j} : Finset (Fin L)) = univ := by
    apply closed _ (by simp)
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_insert_of_mem (mem_singleton.mpr (hf he.2))
    · rw [mem_singleton.mp hk, ← hf he.1]
      exact mem_insert_self _ _
  have hle := card_insert_le i ({j} : Finset (Fin L))
  rw [hcl, card_univ, Fintype.card_fin, card_singleton] at hle
  omega

variable {A S : Finset (Sym2 V)}

/-- A ring of length `L` has `L` edges. -/
public theorem IsRing.card (ha : IsRing L A) : A.card = L := by
  obtain ⟨h, f, hf, rfl⟩ := ha
  rw [boundary, card_image_of_injective _ (edge_inj h hf), card_univ, Fintype.card_fin]

/-- A ring of length `L` has `L` vertices. -/
public theorem IsRing.vertices (ha : IsRing L A) : (ends A).card = L := by
  obtain ⟨_, f, hf, rfl⟩ := ha
  rw [ends_boundary, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-- Each edge of a ring has two distinct endpoints. -/
public theorem IsRing.pair (ha : IsRing L A) {e : Sym2 V} (he : e ∈ A) :
    e.toFinset.card = 2 := by
  obtain ⟨h, f, hf, rfl⟩ := ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp he
  have hne : finRotate L i ≠ i := by
    rw [← Equiv.Perm.mem_support, support_finRotate_of_le (by omega : 2 ≤ L)]
    exact mem_univ _
  rw [Sym2.toFinset_mk_eq, card_pair (hf.ne hne.symm)]

/-- Every nonempty proper subset of the edges of a ring has more vertices than edges. -/
public theorem IsRing.expands (ha : IsRing L A) (hs : S.Nonempty) (hsub : S ⊂ A) :
    S.card < (ends S).card := by
  obtain ⟨hl, f, hf, rfl⟩ := ha
  obtain ⟨J, _, rfl⟩ := subset_image_iff.mp hsub.1
  have hj : J.Nonempty := Nonempty.of_image hs
  have hne : J ≠ univ := by
    rintro rfl
    exact hsub.2 subset_rfl
  let K := J ∪ J.image (finRotate L)
  have hk : J ⊂ K := by
    refine ⟨subset_union_left, fun h => hne (closed J hj ?_)⟩
    exact fun i hi => h (mem_union_right _ (mem_image_of_mem _ hi))
  rw [card_image_of_injective _ (edge_inj hl hf), ends, image_biUnion]
  refine (card_lt_card hk).trans_le ?_
  rw [← card_image_of_injective K hf]
  apply card_le_card
  rintro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hi with hi | hi
  · exact mem_biUnion.mpr ⟨i, hi, by simp⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨j, hj, by simp⟩

/-- The position `2i` in an array of length `2d`. -/
@[expose] public def evenSlot (i : Fin d) : Fin (2 * d) := ⟨2 * i.val, by omega⟩

/-- The position `2i+1` in an array of length `2d`. -/
@[expose] public def oddSlot (i : Fin d) : Fin (2 * d) := ⟨2 * i.val + 1, by omega⟩

/-- Every position in an array of length `2d` has an even or odd index. -/
public theorem slots (j : Fin (2 * d)) : ∃ i : Fin d, j = evenSlot i ∨ j = oddSlot i := by
  refine ⟨⟨j.val / 2, by omega⟩, ?_⟩
  simp only [Fin.ext_iff, evenSlot, oddSlot]
  omega

/-- The successor of `2i` is `2i+1`. -/
public theorem rotate_even (i : Fin d) : finRotate _ (evenSlot i) = oddSlot i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add_one_of_lt' (by simp only [evenSlot]; omega)]
  rfl

/-- The successor of `2i+1` is the even position indexed by the cyclic successor of `i`. -/
public theorem rotate_odd (i : Fin d) : finRotate _ (oddSlot i) = evenSlot (finRotate d i) := by
  have step {n : ℕ} (j : Fin n) : (finRotate _ j).val = (j.val + 1) % n := by
    cases n with
    | zero => exact j.elim0
    | succ k =>
      rw [coe_finRotate]
      split
      · subst j; simp
      · rw [Nat.mod_eq_of_lt]
        simp only [Fin.ext_iff, Fin.val_last] at *
        omega
  apply Fin.ext
  simp only [step, oddSlot, evenSlot]
  rw [show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega, Nat.mul_mod_mul_left]

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
