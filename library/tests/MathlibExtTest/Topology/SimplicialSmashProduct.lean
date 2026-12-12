/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.SimplicialSmashProduct

/-!
# Tests for the smash product of pointed simplicial sets

These examples apply
`MathlibExt.Topology.SimplicialSmashProductWanted.exists_smash_product` to
constant simplicial sets on three elements. They check collapse along both
basepoint axes, separation of non-basepoint pairs, surjectivity, induced
simplicial maps, and preservation of the basepoint, including mixed universes.

## References

M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, Journal of the
American Mathematical Society 13 (2000), §§1.1 and 2.1,
DOI: 10.1090/S0894-0347-99-00320-3.
-/

open CategoryTheory

namespace MathlibExtTest.Topology.SimplicialSmashProduct

private abbrev three : SSet.{0} :=
  { obj := fun _ => Fin 3
    map := fun _ => ↾id }

example :
    ∃ (Z : SSet.{0}) (z₀ : ∀ n : SimplexCategoryᵒᵖ, Z.obj n)
      (q : ∀ n : SimplexCategoryᵒᵖ, Fin 3 × Fin 3 → Z.obj n),
      (∀ n, Function.Surjective (q n)) ∧
      (∀ n, q n (0, 1) = q n (2, 0)) ∧
      (∀ n, q n (0, 1) = z₀ n ∧ q n (2, 0) = z₀ n) ∧
      (∀ n, q n (1, 1) ≠ z₀ n) ∧
      (∀ n, q n (1, 1) ≠ q n (1, 2)) ∧
      (∀ n (a b : Fin 3 × Fin 3), a.1 ≠ 0 → a.2 ≠ 0 →
        (q n a = q n b ↔ a = b)) ∧
      (∀ n m (f : n ⟶ m), Z.map f (q n (1, 2)) = q m (1, 2)) ∧
      (∀ n m (f : n ⟶ m), Z.map f (z₀ n) = z₀ m) := by
  obtain ⟨Z, z₀, q, hsurj, heq, hmap, hpoint, hbase⟩ :=
    MathlibExt.Topology.SimplicialSmashProductWanted.exists_smash_product
      three three (fun _ => 0) (fun _ => 0) (by intros; rfl) (by intros; rfl)
  refine ⟨Z, z₀, q, hsurj, ?_, ?_, ?_, ?_, ?_, ?_, hbase⟩
  · intro n
    exact (heq n (0, 1) (2, 0)).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  · intro n
    exact ⟨(hpoint n (0, 1)).2 (Or.inl rfl), (hpoint n (2, 0)).2 (Or.inr rfl)⟩
  · intro n h
    have h' := (hpoint n (1, 1)).1 h
    simp at h'
  · intro n h
    have h' := (heq n (1, 1) (1, 2)).1 h
    simp at h'
  · intro n a b ha hb
    exact (heq n a b).trans (by simp [ha, hb])
  · intro n m f
    exact hmap n m f (1, 2)

example :
    ∃ (Z : SSet.{1})
      (q : ∀ n : SimplexCategoryᵒᵖ, ULift.{1} (Fin 3) × Fin 3 → Z.obj n),
      ∀ n, q n (ULift.up 1, 1) ≠ q n (ULift.up 2, 1) := by
  obtain ⟨Z, _, q, _, heq, _, _, _⟩ :=
    MathlibExt.Topology.SimplicialSmashProductWanted.exists_smash_product
      ({ obj := fun _ => ULift.{1} (Fin 3)
         map := fun _ => ↾id } : SSet.{1})
      three (fun _ => ULift.up 0) (fun _ => 0) (by intros; rfl) (by intros; rfl)
  refine ⟨Z, q, ?_⟩
  intro n h
  have h' := (heq n (ULift.up 1, 1) (ULift.up 2, 1)).1 h
  simp at h'

end MathlibExtTest.Topology.SimplicialSmashProduct
