/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.BinaryMinor

/-!
# Cycles and Eulerian duality for finite binary matroids

The cycles are the subsets meeting every cocircuit evenly. A finite binary matroid is
Eulerian if and only if its dual is bipartite, and bipartite if and only if its dual is
Eulerian.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).

Source: D. J. A. Welsh, "Euler and bipartite matroids", Journal of Combinatorial Theory 6
(1969) (not read; unverified).
-/

public section

namespace Matroid

open Set

universe v

variable {α : Type v} {M : Matroid α} [M.Finite]

private lemma circuit_partition_iff_even (hM : IsRepresentableOver.{0, v, v} (ZMod 2) M)
    (X : Set α) (hX : X ⊆ M.E) :
    (∃ L : List (Set α), (∀ C ∈ L, M.IsCircuit C) ∧ L.Pairwise Disjoint ∧
      (⋃ C ∈ L, C) = X) ↔ ∀ D, M.IsCocircuit D → Even (X ∩ D).ncard := by
  have parity := (binary_circuit_tests M).1.mp hM
  constructor
  · rintro ⟨L, hc, hd, rfl⟩ D hD
    exact Matroid.Internal.even_ncard_inter_listUnion (M.ground_finite.subset hD.subset_ground) hd
      fun C hC ↦ parity C D (hc C hC) hD
  intro he
  induction hsize : X.ncard using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    obtain rfl | ⟨e, heX⟩ := X.eq_empty_or_nonempty
    · exact ⟨[], by simp, by simp, by simp⟩
    -- An independent set containing e has a cocircuit meeting it just at e.
    have hdep : M.Dep X := by
      refine (not_indep_iff hX).mp fun hind ↦ ?_
      obtain ⟨D, hD, hd⟩ := hind.exists_isCocircuit_inter_eq_mem heX
      simpa [inter_comm X, hd] using he D hD
    obtain ⟨C, hCX, hC⟩ := hdep.exists_isCircuit_subset
    have hfin := M.ground_finite.subset hX
    have hlt : (X \ C).ncard < n := by
      rw [← hsize]
      obtain ⟨i, hi⟩ := hC.nonempty
      exact ncard_lt_ncard ⟨sdiff_subset, fun h ↦ (h (hCX hi)).2 hi⟩ hfin
    have rem (D : Set α) (hD : M.IsCocircuit D) : Even ((X \ C) ∩ D).ncard := by
      have hsub : C ∩ D ⊆ X ∩ D := inter_subset_inter_left D hCX
      have h := he D hD
      rw [← ncard_sdiff_add_ncard_of_subset hsub (hfin.inter_of_left _), Nat.even_add] at h
      rw [show (X \ C) ∩ D = (X ∩ D) \ (C ∩ D) by ext; simp; grind]
      exact h.mpr (parity C D hC hD)
    obtain ⟨L, hc, hd, hu⟩ := ih _ hlt (X \ C) (sdiff_subset.trans hX) rem rfl
    refine ⟨C :: L, List.forall_mem_cons.mpr ⟨hC, hc⟩, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_⟩
    · have hdis : Disjoint C (⋃ A ∈ L, A) := by rw [hu]; exact disjoint_sdiff_right
      simpa [disjoint_iUnion_right] using hdis
    · rw [show (⋃ A ∈ C :: L, A) = C ∪ ⋃ A ∈ L, A by ext; simp, hu, union_sdiff_cancel hCX]

/-- In a matroid $M$ with finite ground set $E$ represented over the two-element field,
a subset of $E$ is a union of pairwise disjoint circuits exactly when it meets each
cocircuit evenly. The empty union is allowed. Call a matroid Eulerian if its ground set
is such a union and bipartite if all its circuits are even. Then $M$ is Eulerian exactly
when its dual is bipartite, and bipartite exactly when its dual is Eulerian. -/
theorem binary_even_cocircuit_test (hM : IsRepresentableOver.{0, v, v} (ZMod 2) M) :
    let cycle := fun (N : Matroid α) (X : Set α) ↦
      ∃ L : List (Set α), (∀ C ∈ L, N.IsCircuit C) ∧ L.Pairwise Disjoint ∧ (⋃ C ∈ L, C) = X
    (∀ X ⊆ M.E, cycle M X ↔ ∀ D, M.IsCocircuit D → Even (X ∩ D).ncard) ∧
    (cycle M M.E ↔ ∀ D, M✶.IsCircuit D → Even D.ncard) ∧
    ((∀ C, M.IsCircuit C → Even C.ncard) ↔ cycle M✶ M✶.E) := by
  intro cycle
  have ground (N : Matroid α) [N.Finite] (hN : IsRepresentableOver.{0, v, v} (ZMod 2) N) :
      cycle N N.E ↔ ∀ D, N✶.IsCircuit D → Even D.ncard := by
    refine (circuit_partition_iff_even hN N.E (Subset.rfl)).trans ?_
    exact forall_congr' fun D ↦ forall_congr' fun hD : N.IsCocircuit D ↦ by
      rw [inter_eq_self_of_subset_right hD.subset_ground]
  refine ⟨circuit_partition_iff_even hM, ground M hM, ?_⟩
  simpa only [dual_dual] using (ground M✶ (binary_dual_and_minors hM).1).symm

end Matroid
