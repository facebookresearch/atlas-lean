/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Listing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# From one-level parts to conjugate Hessenberg functions

Sorting vertices by level and then part number makes every strict lower set an initial segment.
The segment lengths are nondecreasing; `cut j` counts predecessors of the zero-based vertex `j`.
-/

namespace StanleyStembridge

/-- A conjugate Hessenberg function on `n` ordered vertices: `cut j` is the number of initial
vertices below `j`. The vertex `j` itself is never in this segment. -/
public structure Hessenberg (n : ℕ) where
  /-- Number of predecessors. -/
  cut : Fin n → ℕ
  /-- Later vertices have weakly larger initial segments. -/
  mono : Monotone cut
  /-- In zero-based indexing at most `j.val` vertices can precede `j`. -/
  bound : ∀ j, cut j ≤ j.val

/-- In a lower-closed subset of the finite ordinal, membership is the strict bound given by
its cardinality. -/
public theorem mem_initial_iff {n : ℕ} {S : Finset (Fin n)}
    (hl : ∀ i j, i ≤ j → j ∈ S → i ∈ S) {i : Fin n} : i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have h : Finset.Iic i ⊆ S := fun z hz => hl z i (Finset.mem_Iic.mp hz) hi
    have hk := Finset.card_le_card h
    rw [Fin.card_Iic] at hk
    omega
  · intro h
    by_contra hi
    have hs : S ⊆ Finset.Iio i := fun z hz => Finset.mem_Iio.mpr <|
      lt_of_not_ge (fun hle => hi (hl i z hle hz))
    exact h.not_ge (Fin.card_Iio i ▸ Finset.card_le_card hs)

/-- A listing in which each part occupies just one level has a labeling by `Fin n` for which
the predecessors of every vertex `j` are exactly the first `e.cut j` vertices of a conjugate
Hessenberg function `e`. -/
public theorem Listing.exists_hessenberg {V : Type*} [Fintype V] (L : Listing V)
    (hone : ∀ x y, L.part x = L.part y → L.level x = L.level y) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (e : Hessenberg (Fintype.card V)),
      ∀ i j, L.Before (v i) (v j) ↔ i.val < e.cut j := by
  classical
  let n := Fintype.card V
  let orig : Fin n ≃ V := (Fintype.equivFin V).symm
  let key (i : Fin n) := toLex (L.level (orig i), L.part (orig i))
  let v := (Tuple.sort key).trans orig
  have sorted {i j : Fin n} (hij : i ≤ j) : L.level (v i) < L.level (v j) ∨
      L.level (v i) = L.level (v j) ∧ L.part (v i) ≤ L.part (v j) :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort key hij)
  have hb (i j : Fin n) : L.Before (v i) (v j) ↔ L.level (v i) + 2 ≤ L.level (v j) ∨
      L.level (v i) + 1 = L.level (v j) ∧ L.part (v i) < L.part (v j) := by
    unfold Listing.Before
    constructor
    · rintro (h | ⟨h, hp | ⟨he, _⟩⟩)
      · exact .inl h
      · exact .inr ⟨h, hp⟩
      · have he' := hone _ _ he; omega
    · exact Or.imp id (fun ⟨h, hp⟩ => ⟨h, Or.inl hp⟩)
  let S (j : Fin n) := Finset.univ.filter fun i => L.Before (v i) (v j)
  have hm {i j : Fin n} : i ∈ S j ↔ L.Before (v i) (v j) := by simp [S]
  have down (j i k : Fin n) (hik : i ≤ k) (hk : k ∈ S j) : i ∈ S j := by
    apply hm.mpr
    rw [hb]
    have h₁ := sorted hik
    have h₂ := (hb _ _).mp (hm.mp hk)
    omega
  have grow {i j : Fin n} (hij : i ≤ j) : S i ⊆ S j := by
    intro k hk
    apply hm.mpr
    rw [hb]
    have h₁ := sorted hij
    have h₂ := (hb _ _).mp (hm.mp hk)
    omega
  have bound (j : Fin n) : (S j).card ≤ j.val := by
    apply Nat.le_of_not_gt
    intro h
    have hj := hm.mp ((mem_initial_iff (i := j) (down j)).mpr h)
    have hf := (hb j j).mp hj
    omega
  exact ⟨v, ⟨fun j => (S j).card, fun _ _ h => Finset.card_le_card (grow h), bound⟩,
    fun i j => hm.symm.trans (mem_initial_iff (i := i) (down j))⟩

end StanleyStembridge
