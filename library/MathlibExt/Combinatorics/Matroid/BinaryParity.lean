/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.BinaryCycleSpace

/-!
# Circuit tests for binarity

For a finite matroid, representability over the two-element field is equivalent to each
of two conditions: even circuit-cocircuit intersections and decomposition of symmetric
differences of distinct circuits into pairwise disjoint circuits.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).
-/

public section

open Set
open scoped symmDiff

universe v w

-- A finite test set meets a disjoint union evenly if it meets each block evenly.
lemma Matroid.Internal.even_ncard_inter_listUnion {α : Type v} {D : Set α} (hD : D.Finite)
    {L : List (Set α)} (hd : L.Pairwise Disjoint) (he : ∀ C ∈ L, Even (C ∩ D).ncard) :
    Even ((⋃ C ∈ L, C) ∩ D).ncard := by
  induction L with
  | nil => simp
  | cons C L ih =>
    obtain ⟨hc, hl⟩ := List.pairwise_cons.mp hd
    have disj : Disjoint C (⋃ T ∈ L, T) := by simpa [disjoint_iUnion_right] using hc
    have eq : (⋃ T ∈ C :: L, T) = C ∪ ⋃ T ∈ L, T := by ext; simp
    rw [eq, union_inter_distrib_right,
      ncard_union_eq (disj.mono inter_subset_left inter_subset_left) (hD.inter_of_right _)
        (hD.inter_of_right _)]
    exact (he C (by simp)).add (ih hl fun T ht ↦ he T (by simp [ht]))

namespace Matroid

variable {α : Type v} {M : Matroid α} [M.Finite]

private lemma symmDiff_partition_of_representation
    (R : DivisionRingRepresentation.{0, v, w} (ZMod 2) M) {C T : Set α}
    (hC : M.IsCircuit C) (hT : M.IsCircuit T) :
    ∃ L : List (Set α), (∀ A ∈ L, M.IsCircuit A) ∧ L.Pairwise Disjoint ∧
      (⋃ A ∈ L, A) = C ∆ T := by
  classical
  let _ := M.ground_finite.fintype
  let K := LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec)
  let S (x : M.E → (ZMod 2)ᵐᵒᵖ) := Finset.univ.filter fun i ↦ x i ≠ 0
  let U (s : Finset M.E) := Subtype.val '' (s : Set M.E)
  have lift (A : Set α) (hA : M.IsCircuit A) : ∃ x ∈ K, U (S x) = A := by
    let x : M.E → (ZMod 2)ᵐᵒᵖ := fun i ↦ if i.val ∈ A then 1 else 0
    have hx : U (S x) = A := by
      have eq : (S x : Set M.E) = Subtype.val ⁻¹' A := by ext; simp [S, x]
      unfold U
      rw [eq, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_self_of_subset_left hA.subset_ground]
    refine ⟨x, (R.binary_cycleSpace_eq_ker.1 x).mpr ⟨[S x], ?_, by simp, by simp [S]⟩, hx⟩
    rw [List.forall_mem_singleton]
    exact show M.IsCircuit (U (S x)) from hx.symm ▸ hA
  obtain ⟨x, hx, hxc⟩ := lift C hC
  obtain ⟨y, hy, hyt⟩ := lift T hT
  obtain ⟨L, hc, hd, hu⟩ := (R.binary_cycleSpace_eq_ker.1 (x + y)).mp (K.add_mem hx hy)
  refine ⟨L.map U, by simpa [U] using hc, List.pairwise_map.mpr ?_, ?_⟩
  · exact hd.imp fun h ↦ disjoint_image_of_injective Subtype.val_injective (by simpa using h)
  · have union_eq (l : List (Finset M.E)) :
        (⋃ A ∈ l.map U, A) = U (l.foldr (· ∪ ·) ∅) := by
      induction l with
      | nil => simp [U]
      | cons s l ih =>
        rw [List.map_cons, List.foldr_cons, show U (s ∪ _) = U s ∪ U (l.foldr (· ∪ ·) ∅) by
          simp [U, image_union], ← ih]
        ext; simp
    rw [union_eq, hu, R.binary_cycleSpace_eq_ker.2, ← hxc, ← hyt]
    exact congrArg (Set.image Subtype.val) Finset.coe_symmDiff |>.trans
      (image_symmDiff Subtype.val_injective _ _)

-- Cancel two points of the intersection with a second circuit, then use the smaller
-- intersection size on every block of the resulting partition.
private lemma even_inter_of_symmDiff_partition
    (h : ∀ C T, M.IsCircuit C → M.IsCircuit T → C ≠ T →
      ∃ L : List (Set α), (∀ A ∈ L, M.IsCircuit A) ∧ L.Pairwise Disjoint ∧
        (⋃ A ∈ L, A) = C ∆ T) {C D : Set α} (hC : M.IsCircuit C) (hD : M.IsCocircuit D) :
    Even (C ∩ D).ncard := by
  have hfin := M.ground_finite.subset hD.subset_ground
  induction nEq : (C ∩ D).ncard using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    rcases hC.isCocircuit_disjoint_or_nontrivial_inter hD with hd | hn
    · rw [← nEq, disjoint_iff_inter_eq_empty.mp hd]; simp
    obtain ⟨e, he, f, hf, hef⟩ := hn
    have hind := hD.isCircuit.sdiff_singleton_indep he.2
    obtain ⟨T, hT', hTf⟩ := hind.exists_isCocircuit_inter_eq_mem
      (show f ∈ D \ {e} from ⟨hf.2, hef.symm⟩)
    have hT := dual_isCocircuit_iff.mp hT'
    have hTe : e ∈ T := by
      by_contra heT
      exact hT.inter_isCocircuit_ne_singleton hD (e := f) ((show T ∩ D = T ∩ (D \ {e}) by
        ext; simp; grind).trans hTf)
    have hpair : T ∩ D = {e, f} := by
      rw [← hTf]
      ext; simp; grind
    have hsub : T ∩ D ⊆ C ∩ D := by rw [hpair]; exact pair_subset he hf
    have ht : (T ∩ D).ncard = 2 := by rw [hpair, ncard_pair hef]
    by_cases eq : C = T
    · rw [← nEq, eq, ht]; exact even_two
    obtain ⟨L, hc, hd, hu⟩ := h C T hC hT eq
    have hsize : ((⋃ A ∈ L, A) ∩ D).ncard + 2 = n := by
      rw [hu, inter_symmDiff_distrib_right, symmDiff_of_ge hsub, ← ht,
        ncard_sdiff_add_ncard_of_subset hsub (hfin.inter_of_right _), nEq]
    rw [← hsize]
    refine Even.add (Matroid.Internal.even_ncard_inter_listUnion hfin hd ?_) even_two
    intro A hA
    have hA' : A ⊆ ⋃ B ∈ L, B := fun _ ha ↦ mem_iUnion₂.mpr ⟨A, hA, ha⟩
    have hle := ncard_le_ncard (inter_subset_inter_left D hA') (hfin.inter_of_right _)
    exact ih (A ∩ D).ncard (by omega) (hc A hA) rfl

-- The rows of this representation are indexed by all cocircuits, including when
-- there are none. A row isolating an independent element detects its coefficient.
private lemma representable_of_even_inter
    (h : ∀ C D, M.IsCircuit C → M.IsCocircuit D → Even (C ∩ D).ncard) :
    IsRepresentableOver.{0, v, v} (ZMod 2) M := by
  classical
  let ι := {D : Set α // M.IsCocircuit D}
  let v : M.E → ι → (ZMod 2)ᵐᵒᵖ := fun i D ↦ if i.val ∈ D.val then 1 else 0
  rw [isRepresentableOver_iff]
  refine ⟨{ V := ι → (ZMod 2)ᵐᵒᵖ, vec := v, indep_iff := ?_ }⟩
  intro S
  rw [linearIndepOn_iff']
  constructor
  · intro hI s g hs hz i hi
    obtain ⟨D, hD, hDi⟩ := hI.exists_isCocircuit_inter_eq_mem (mem_image_of_mem _ (hs hi))
    have hiD : i.val ∈ D := (show i.val ∈ D ∩ (Subtype.val '' S) by simp [hDi]).1
    have he := congrFun hz (⟨D, hD⟩ : ι)
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi] at he
    · simpa [v, hiD] using he
    · intro j hj hji
      have hjD : j.val ∉ D := fun hj' ↦ hji (Subtype.ext (show j.val ∈ ({i.val} : Set α) from
        hDi ▸ (show j.val ∈ D ∩ (Subtype.val '' S) from ⟨hj', mem_image_of_mem _ (hs hj)⟩)))
      simp [v, hjD]
  · intro hlin
    by_contra hdep
    have hS : Subtype.val '' S ⊆ M.E := fun _ ⟨i, _, hi⟩ ↦ hi ▸ i.property
    obtain ⟨C, hCS, hC⟩ := ((not_indep_iff hS).mp hdep).exists_isCircuit_subset
    let s : Finset M.E := (hC.finite.preimage Subtype.val_injective.injOn).toFinset
    have hs : (s : Set M.E) = Subtype.val ⁻¹' C := Set.Finite.coe_toFinset _
    have hsS : (s : Set M.E) ⊆ S := by
      rw [hs]; exact (preimage_mono hCS).trans (preimage_image_eq _ Subtype.val_injective).subset
    have hz : ∑ i ∈ s, v i = 0 := by
      funext D
      rw [Finset.sum_apply]
      change (∑ i ∈ s, if i.val ∈ D.val then (1 : (ZMod 2)ᵐᵒᵖ) else 0) = 0
      rw [Finset.sum_boole]
      have hcard : (s.filter fun i ↦ i.val ∈ D.val).card = (C ∩ D.val).ncard := by
        rw [← ncard_coe_finset, Finset.coe_filter]
        change ((s : Set M.E) ∩ Subtype.val ⁻¹' D.val).ncard = _
        rw [hs, ← preimage_inter]
        exact ncard_preimage_of_injective_subset_range Subtype.val_injective
          (by rw [Subtype.range_coe]; exact inter_subset_left.trans hC.subset_ground)
      apply MulOpposite.unop_injective
      rw [MulOpposite.unop_natCast, MulOpposite.unop_zero, hcard]
      exact ZMod.natCast_eq_zero_iff_even.mpr (h C D.val hC D.property)
    obtain ⟨e, he⟩ := hC.nonempty
    let i : M.E := ⟨e, hC.subset_ground he⟩
    have hi : i ∈ (s : Set M.E) := hs.symm ▸ (show i ∈ Subtype.val ⁻¹' C from he)
    exact one_ne_zero (hlin s (fun _ ↦ 1) hsS (by simpa using hz) i hi)

/-- For a matroid $M$ with finite ground set, representation over the two-element field
is equivalent to each of the following: every circuit meets every cocircuit evenly;
the symmetric difference of any two distinct circuits is a union of pairwise disjoint
circuits. A cocircuit is a circuit of the dual. -/
theorem binary_circuit_tests (M : Matroid α) [M.Finite] :
    (IsRepresentableOver.{0, v, v} (ZMod 2) M ↔
      ∀ C D, M.IsCircuit C → M.IsCocircuit D → Even (C ∩ D).ncard) ∧
    (IsRepresentableOver.{0, v, v} (ZMod 2) M ↔
      ∀ C T, M.IsCircuit C → M.IsCircuit T → C ≠ T →
        ∃ L : List (Set α), (∀ A ∈ L, M.IsCircuit A) ∧ L.Pairwise Disjoint ∧
          (⋃ A ∈ L, A) = C ∆ T) := by
  have forward := fun (h : IsRepresentableOver.{0, v, v} (ZMod 2) M) C T
      (hC : M.IsCircuit C) (hT : M.IsCircuit T) (_ : C ≠ T) ↦
    symmDiff_partition_of_representation ((isRepresentableOver_iff _ _).mp h).some hC hT
  have parity := fun h C D (hC : M.IsCircuit C) (hD : M.IsCocircuit D) ↦
    even_inter_of_symmDiff_partition h hC hD
  exact ⟨⟨parity ∘ forward, representable_of_even_inter⟩,
    ⟨forward, representable_of_even_inter ∘ parity⟩⟩

end Matroid
