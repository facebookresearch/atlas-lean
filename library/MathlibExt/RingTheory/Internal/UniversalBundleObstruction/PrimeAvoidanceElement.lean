/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-!
# Prime avoidance with an element

If an ideal `I` is contained neither in an ideal `J` nor in any of finitely many prime ideals, it
has an element outside all of them.
-/

namespace MathlibExt.RingTheory.PrimeAvoidanceElement.Internal

variable {R : Type*} [CommRing R]

-- **Prime avoidance, element form.** In a commutative ring, an ideal `I` contained neither in the
-- ideal `J` nor in any of finitely many prime ideals has an element outside all of them.
theorem exists_mem_not_mem {ι : Type*} (s : Finset ι) (P : ι → Ideal R)
    (hP : ∀ i ∈ s, (P i).IsPrime) (I J : Ideal R) (hIJ : ¬ I ≤ J) (hIP : ∀ i ∈ s, ¬ I ≤ P i) :
    ∃ t ∈ I, t ∉ J ∧ ∀ i ∈ s, t ∉ P i := by
  classical
  by_contra h
  push Not at h
  let f : Option ι → Ideal R := fun o ↦ o.elim J P
  have hsub : (I : Set R) ⊆ f none ∪ f none ∪ ⋃ i ∈ (↑(s.map ⟨some, Option.some_injective _⟩) :
      Set (Option ι)), f i := by
    intro t ht
    by_cases htJ : t ∈ J
    · exact Or.inl (Or.inl htJ)
    · obtain ⟨i, hi, hti⟩ := h t ht htJ
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨some i, ?_, hti⟩)
      simp [hi]
  rw [Ideal.subset_union_prime' (fun o ho ↦ by
    rw [Finset.mem_map] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    exact hP i hi)] at hsub
  rcases hsub with h1 | h1 | ⟨o, ho, h1⟩
  · exact hIJ h1
  · exact hIJ h1
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    exact hIP i hi h1

end MathlibExt.RingTheory.PrimeAvoidanceElement.Internal
