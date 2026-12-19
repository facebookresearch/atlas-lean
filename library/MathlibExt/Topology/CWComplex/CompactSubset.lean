/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.CWComplex.Classical.Subcomplex

import Mathlib.Topology.DiscreteSubset

/-!
# Compact subsets of CW complexes

A compact subset of a CW complex meets only finitely many cells, and a compact subset of the
complex lies in a finite subcomplex. Both are stated for classical relative CW complexes in a
Hausdorff space, which include the absolute ones (empty base).

## Main results

* `Topology.RelCWComplex.finite_setOf_inter_openCell_nonempty`: a compact subset of a Hausdorff
  space meets only finitely many open cells of a relative CW complex.
* `Topology.RelCWComplex.exists_finite_subcomplex_superset`: a compact subset of a relative CW
  complex lies in a subcomplex with finitely many cells.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, online edition, Appendix,
  "Topology of Cell Complexes", Proposition A.1 and its proof, p. 520.
-/

@[expose] public section

open Set Metric

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

/-- Two cells whose open cells share a point are the same cell. -/
private lemma sigma_eq_of_mem_openCell [RelCWComplex C D] {c d : Σ n, cell C n} {x : X}
    (hc : x ∈ openCell c.1 c.2) (hd : x ∈ openCell d.1 d.2) : c = d := by
  by_contra hne
  exact (disjoint_openCell_of_ne hne).notMem_of_mem_left hc hd

/-- **Compact sets meet finitely many cells.** Let $C$ be a CW complex relative to $D$ in a
Hausdorff space $X$. Every compact subset $K \subseteq X$ meets only finitely many open cells
of $C$: the set of cells $e$ of $C$ with $K \cap e \neq \emptyset$ is finite.

For an absolute CW complex (empty $D$) and $K \subseteq C$, this is the first step of the
proof of Proposition A.1 in A. Hatcher, *Algebraic Topology*, Appendix, "Topology of Cell
Complexes", p. 520. -/
theorem finite_setOf_inter_openCell_nonempty [T2Space X] [RelCWComplex C D] {K : Set X}
    (hK : IsCompact K) :
    {c : Σ n, cell C n | (K ∩ openCell c.1 c.2).Nonempty}.Finite := by
  classical
  set I := {c : Σ n, cell C n | (K ∩ openCell c.1 c.2).Nonempty}
  choose f hf using fun c : I ↦ c.2
  have hfK (c : I) : f c ∈ K := (hf c).1
  have hfc (c : I) : f c ∈ openCell c.1.1 c.1.2 := (hf c).2
  have hinj : Function.Injective f := fun c c' h ↦
    Subtype.ext (sigma_eq_of_mem_openCell (hfc c) (h ▸ hfc c'))
  -- Each open cell contains at most one chosen point.
  have hsub (d : Σ n, cell C n) : (range f ∩ openCell d.1 d.2).Subsingleton := by
    rintro _ ⟨⟨c, rfl⟩, hc⟩ _ ⟨⟨c', rfl⟩, hc'⟩
    rw [hinj.eq_iff]
    exact Subtype.ext ((sigma_eq_of_mem_openCell (hfc c) hc).trans
      (sigma_eq_of_mem_openCell (hfc c') hc').symm)
  -- Every subset of the chosen points is closed.
  have hclosed (T : Set X) (hT : T ⊆ range f) : IsClosed T := by
    have hTC : T ⊆ C := by
      rintro _ hx
      obtain ⟨c, rfl⟩ := hT hx
      exact openCell_subset_complex _ _ (hfc c)
    refine (RelCWComplex.closed C T hTC).2 ⟨fun n j ↦ ?_, ?_⟩
    · obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_openCell n j
      let F : Set (Σ n, cell C n) :=
        insert ⟨n, j⟩ (⋃ m ∈ Finset.range n, Sigma.mk m '' (J m : Set (cell C m)))
      have hF : F.Finite :=
        ((Finset.range n).finite_toSet.biUnion fun m _ ↦ (J m).finite_toSet.image _).insert _
      refine Set.Finite.isClosed (Set.Finite.subset
        (hF.biUnion fun d _ ↦ (hsub d).finite) ?_)
      rintro x ⟨hxT, hxj⟩
      have hxf := hT hxT
      obtain ⟨c, rfl⟩ := hxf
      rw [← cellFrontier_union_openCell_eq_closedCell] at hxj
      simp only [mem_iUnion, exists_prop]
      rcases hxj with hxj | hxj
      · rcases hJ hxj with hxD | hxJ
        · exact absurd hxD ((disjointBase c.1.1 c.1.2).notMem_of_mem_left (hfc c))
        · simp only [mem_iUnion, exists_prop] at hxJ
          obtain ⟨m, hm, i, hi, hxi⟩ := hxJ
          refine ⟨⟨m, i⟩, mem_insert_of_mem _ ?_, ⟨mem_range_self c, hxi⟩⟩
          simp only [Finset.mem_range, mem_iUnion, mem_image, Finset.mem_coe,
            exists_prop]
          exact ⟨m, hm, i, hi, rfl⟩
      · exact ⟨⟨n, j⟩, mem_insert _ _, ⟨mem_range_self c, hxj⟩⟩
    · convert isClosed_empty
      refine eq_empty_iff_forall_notMem.2 fun x ⟨hxT, hxD⟩ ↦ ?_
      obtain ⟨c, rfl⟩ := hT hxT
      exact (disjointBase c.1.1 c.1.2).notMem_of_mem_left (hfc c) hxD
  -- The chosen points form a compact discrete set, hence a finite one.
  have hcpt : IsCompact (range f) :=
    hK.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hfK)
  have hdisc : IsDiscrete (range f) := isDiscrete_iff_forall_mem_exists_isClosed.2
    fun s hs ↦ ⟨s, hclosed s hs, inter_eq_left.2 hs⟩
  have : _root_.Finite (range f) := (hcpt.finite hdisc).to_subtype
  exact Set.finite_coe_iff.1 (Finite.of_injective (rangeFactorization f)
    fun c c' h ↦ hinj (congrArg Subtype.val h))

/-- A set of cells is closed under taking boundaries when each of its closed cells lies in
the base together with the open cells of the set. -/
private def IsBoundaryClosed [RelCWComplex C D] (J : Set (Σ n, cell C n)) : Prop :=
  ∀ c ∈ J, closedCell c.1 c.2 ⊆ D ∪ ⋃ d ∈ J, openCell d.1 d.2

private lemma isBoundaryClosed_biUnion [RelCWComplex C D] {ι : Type*} {s : Set ι}
    {G : ι → Set (Σ n, cell C n)} (hG : ∀ i ∈ s, IsBoundaryClosed (D := D) (G i)) :
    IsBoundaryClosed (D := D) (⋃ i ∈ s, G i) := by
  intro c hc
  obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 hc
  exact (hG i hi c hc).trans
    (union_subset_union_right _ (biUnion_subset_biUnion_left (subset_biUnion_of_mem hi)))

/-- Every cell lies in a finite set of cells closed under taking boundaries. -/
private lemma exists_finite_isBoundaryClosed [RelCWComplex C D] (n : ℕ) (i : cell C n) :
    ∃ J : Set (Σ n, cell C n), J.Finite ∧ ⟨n, i⟩ ∈ J ∧ IsBoundaryClosed (D := D) J := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell n i
  let P : Set (Σ m, cell C m) := ⋃ m ∈ Finset.range n, Sigma.mk m '' (I m : Set (cell C m))
  have hP : P.Finite :=
    (Finset.range n).finite_toSet.biUnion fun m _ ↦ (I m).finite_toSet.image _
  have hlt : ∀ d ∈ P, d.1 < n := by
    intro d hd
    simp only [P, Finset.mem_range, mem_iUnion, mem_image, Finset.mem_coe,
      exists_prop] at hd
    obtain ⟨m, hm, j, -, rfl⟩ := hd
    exact hm
  choose! G hGfin hGmem hGcl using fun d (hd : d ∈ P) ↦ ih d.1 (hlt d hd) d.2
  refine ⟨insert ⟨n, i⟩ (⋃ d ∈ P, G d), (hP.biUnion hGfin).insert _, mem_insert _ _, ?_⟩
  have hU := isBoundaryClosed_biUnion (D := D) hGcl
  have hmono : D ∪ ⋃ d ∈ ⋃ d ∈ P, G d, openCell d.1 d.2 ⊆
      D ∪ ⋃ d ∈ insert ⟨n, i⟩ (⋃ d ∈ P, G d), openCell d.1 d.2 :=
    union_subset_union_right _ (biUnion_subset_biUnion_left (subset_insert _ _))
  rintro c (rfl | hc)
  · rw [← cellFrontier_union_openCell_eq_closedCell]
    refine union_subset (hI.trans (union_subset_union_right _ ?_)) ?_
    · refine iUnion₂_subset fun m hm ↦ iUnion₂_subset fun j hj ↦ ?_
      have hd : (⟨m, j⟩ : Σ m, cell C m) ∈ P := by
        simp only [P, Finset.mem_range, mem_iUnion, mem_image, Finset.mem_coe,
          exists_prop]
        exact ⟨m, hm, j, hj, rfl⟩
      exact subset_biUnion_of_mem (u := fun d : Σ m, cell C m ↦ openCell d.1 d.2)
        (mem_insert_of_mem _ (mem_biUnion hd (hGmem _ hd)))
    · exact subset_union_of_subset_right
        (subset_biUnion_of_mem (u := fun d : Σ m, cell C m ↦ openCell d.1 d.2)
          (mem_insert _ _)) _
  · exact (hU c hc).trans hmono

/-- **A compact subset of a CW complex lies in a finite subcomplex.** Let $C$ be a CW complex
relative to $D$ in a Hausdorff space $X$. Every compact subset $K \subseteq C$ is contained in a
subcomplex of $C$ with finitely many cells (in addition to the base $D$).

For an absolute CW complex (empty $D$) this is Proposition A.1 of A. Hatcher, *Algebraic
Topology*, Appendix, "Topology of Cell Complexes", p. 520. -/
theorem exists_finite_subcomplex_superset [T2Space X] [RelCWComplex C D] {K : Set X}
    (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : Subcomplex C, RelCWComplex.Finite (E : Set X) ∧ K ⊆ E := by
  classical
  set F := {c : Σ n, cell C n | (K ∩ openCell c.1 c.2).Nonempty}
  have hF : F.Finite := finite_setOf_inter_openCell_nonempty hK
  choose! G hGfin hGmem hGcl using fun c (_ : c ∈ F) ↦ exists_finite_isBoundaryClosed
    (D := D) c.1 c.2
  set J := ⋃ c ∈ F, G c
  have hJ : J.Finite := hF.biUnion hGfin
  have hJcl : IsBoundaryClosed (D := D) J := isBoundaryClosed_biUnion hGcl
  have hunion : D ∪ ⋃ (n : ℕ) (j : {j : cell C n | (⟨n, j⟩ : Σ n, cell C n) ∈ J}),
      openCell (C := C) n j = D ∪ ⋃ d ∈ J, openCell d.1 d.2 := by
    congr 1
    ext x
    simp only [mem_iUnion, Subtype.exists, mem_ofPred_eq, exists_prop, Sigma.exists]
  let E : Subcomplex C := Subcomplex.mk' C (D ∪ ⋃ d ∈ J, openCell d.1 d.2)
    (fun n ↦ {j : cell C n | (⟨n, j⟩ : Σ n, cell C n) ∈ J})
    (fun n i ↦ hJcl ⟨n, i⟩ i.2) hunion
  refine ⟨E, finite_of_finite_cells ?_, ?_⟩
  · have : _root_.Finite J := hJ.to_subtype
    refine Finite.of_injective (β := J) (fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩) ?_
    rintro ⟨n, j, hj⟩ ⟨n', j', hj'⟩ h
    have h' := congrArg Subtype.val h
    simp only [Sigma.mk.injEq] at h'
    obtain ⟨rfl, h''⟩ := h'
    obtain rfl := eq_of_heq h''
    rfl
  · intro x hx
    have hxC := hKC hx
    rw [← union_iUnion_openCell_eq_complex (C := C) (D := D)] at hxC
    change x ∈ D ∪ ⋃ d ∈ J, openCell d.1 d.2
    rcases hxC with hxD | hxc
    · exact .inl hxD
    · obtain ⟨n, j, hxj⟩ := by simpa only [mem_iUnion] using hxc
      have hc : (⟨n, j⟩ : Σ n, cell C n) ∈ F := ⟨x, hx, hxj⟩
      exact .inr (mem_biUnion (mem_biUnion hc (hGmem _ hc)) hxj)

end Topology.RelCWComplex
