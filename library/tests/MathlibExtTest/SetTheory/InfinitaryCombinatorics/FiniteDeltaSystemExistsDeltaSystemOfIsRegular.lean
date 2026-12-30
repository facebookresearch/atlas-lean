/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.FiniteDeltaSystemExistsDeltaSystemOfIsRegular

/-!
# Tests of the Δ-system lemma

An uncountable family with two overlapping pairs in each disjoint block has a
Δ-system with empty root. Adding a common point gives a Δ-system with nonempty root.
The final corollary specializes the theorem to arbitrary uncountable families of
finite sets, with no bound on their sizes.

## References

* J. D. Monk, *Notes on Set Theory* (July 22, 2024), Theorem 21.29 and Proposition 21.30.
-/

@[expose] public section

open Cardinal Set

namespace MathlibExtTest.SetTheory.InfinitaryCombinatorics
namespace FiniteDeltaSystemExistsDeltaSystemOfIsRegular

private abbrev Index := (ℵ₁ : Cardinal.{0}).ord.ToType

private def petals : Set (Set (Index × Fin 3)) :=
  range (fun i : Index => {(i, 0), (i, 1)}) ∪ range (fun i : Index => {(i, 1), (i, 2)})

private theorem petals_finite : ∀ s ∈ petals, s.Finite := by
  rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact (finite_singleton _).insert _

private theorem petals_size : ℵ₁ ≤ #petals := by
  have hinj : Function.Injective (fun i : Index => ({(i, 0), (i, 1)} : Set (Index × Fin 3))) := by
    intro i j h
    have hm := (Set.ext_iff.1 h (i, 0)).1 (mem_insert _ _)
    rcases hm with hm | hm <;> exact congrArg Prod.fst hm
  calc
    ℵ₁ = #(range (fun i : Index => ({(i, 0), (i, 1)} : Set (Index × Fin 3)))) := by
      rw [mk_range_eq _ hinj, mk_ord_toType]
    _ ≤ #petals := mk_le_mk_of_subset subset_union_left

private theorem point_fiber_finite (x : Index × Fin 3) : {s ∈ petals | x ∈ s}.Finite := by
  refine ((finite_singleton ({(x.1, 1), (x.1, 2)} : Set (Index × Fin 3))).insert
    {(x.1, 0), (x.1, 1)}).subset ?_
  rintro s ⟨(⟨i, rfl⟩ | ⟨i, rfl⟩), hx⟩
  · have hi : x.1 = i := by
      rcases hx with hx | hx <;> exact congrArg Prod.fst hx
    subst i
    exact mem_insert _ _
  · have hi : x.1 = i := by
      rcases hx with hx | hx <;> exact congrArg Prod.fst hx
    subst i
    exact mem_insert_of_mem _ rfl

example : ∃ B ⊆ petals, #B = ℵ₁ ∧ MetaMathlibExt.IsDeltaSystem B ∅ := by
  obtain ⟨B, hBA, hB, r, hr⟩ :=
    MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular
      aleph0_lt_aleph_one isRegular_aleph_one petals petals_finite petals_size
  have hBi : B.Infinite := aleph0_le_mk_set.1 (by rw [hB]; exact aleph0_lt_aleph_one.le)
  obtain ⟨s, hs⟩ := hBi.nonempty
  have hroot : r = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hxr
    have hsub : B \ {s} ⊆ {t ∈ petals | x ∈ t} := by
      intro t ht
      refine ⟨hBA ht.1, ?_⟩
      have hst : s ≠ t := fun he => ht.2 (mem_singleton_iff.2 he.symm)
      have hxst : x ∈ s ∩ t := by rwa [hr hs ht.1 hst]
      exact hxst.2
    exact (hBi.sdiff (finite_singleton s)) ((point_fiber_finite x).subset hsub)
  exact ⟨B, hBA, hB, hroot ▸ hr⟩

private def rootedPetals : Set (Set (Option (Index × Fin 3))) :=
  (fun s => insert none (some '' s)) '' petals

example : ∃ B ⊆ rootedPetals, #B = ℵ₁ ∧
    ∃ r : Set (Option (Index × Fin 3)), none ∈ r ∧ MetaMathlibExt.IsDeltaSystem B r := by
  have hfin : ∀ s ∈ rootedPetals, s.Finite := by
    rintro _ ⟨s, hs, rfl⟩
    exact ((petals_finite s hs).image some).insert none
  have hinj : Function.Injective (fun s : Set (Index × Fin 3) => insert none (some '' s)) := by
    intro s t h
    ext x
    have hx := Set.ext_iff.1 h (some x)
    simpa using hx
  have hsize : ℵ₁ ≤ #rootedPetals := by
    rw [rootedPetals, mk_image_eq hinj]
    exact petals_size
  obtain ⟨B, hBA, hB, r, hr⟩ :=
    MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular
      aleph0_lt_aleph_one isRegular_aleph_one rootedPetals hfin hsize
  have hBi : B.Infinite := aleph0_le_mk_set.1 (by rw [hB]; exact aleph0_lt_aleph_one.le)
  obtain ⟨s, hs⟩ := hBi.nonempty
  obtain ⟨t, ht, htns⟩ := hBi.exists_notMem_finite (finite_singleton s)
  have hts : t ≠ s := fun he => htns (mem_singleton_iff.2 he)
  have hsnone : none ∈ s := by
    obtain ⟨s', _, rfl⟩ := hBA hs
    exact mem_insert _ _
  have htnone : none ∈ t := by
    obtain ⟨t', _, rfl⟩ := hBA ht
    exact mem_insert _ _
  refine ⟨B, hBA, hB, r, ?_, hr⟩
  rw [← hr hs ht hts.symm]
  exact ⟨hsnone, htnone⟩

example {α : Type*} (A : Set (Set α)) (hfin : ∀ s ∈ A, s.Finite) (hunc : ℵ₀ < #A) :
    ∃ B ⊆ A, #B = ℵ₁ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r :=
  MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular
    aleph0_lt_aleph_one isRegular_aleph_one A hfin (aleph_one_le_iff.2 hunc)

end FiniteDeltaSystemExistsDeltaSystemOfIsRegular
end MathlibExtTest.SetTheory.InfinitaryCombinatorics
