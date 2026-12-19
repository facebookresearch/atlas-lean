/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Recognizing subcomplexes and taking their unions and intersections

A subcomplex of a classical CW space is determined by its underlying closed union of open cells.
For a relative complex in a Hausdorff space the subcomplexes form a complete lattice. The empty
join is the base and the empty meet is the whole complex, not necessarily the ambient space.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 7 and Appendix, p. 520, before and in the proof of Proposition A.1. Page numbers here are
  those of that edition.
-/

public section

open Set
namespace Topology

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

/-- **Recognizing a CW subcomplex.** Let $X$ have a classical CW structure. A subset $S$ is
the carrier of a unique subcomplex if and only if it is closed and is a union of cells:
each open cell meeting $S$ lies entirely in $S$. This includes the empty subcomplex.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 7 and Appendix, p. 520 (closed unions of cells). -/
theorem CWComplex.existsUnique_subcomplex_iff (S : Set X) [CWComplex (univ : Set X)] :
    (∃! E : Subcomplex (univ : Set X), (E : Set X) = S) ↔ IsClosed S ∧
      ∀ n (j : cell (univ : Set X) n), (S ∩ openCell n j).Nonempty → openCell n j ⊆ S := by
  constructor
  · rintro ⟨E, rfl, _⟩
    refine ⟨E.closed, fun n j ⟨x, hx, hj⟩ ↦ ?_⟩
    have h : j ∈ E.I n := by
      by_contra hn; exact (E.disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left hj hx
    intro y hy; rw [← RelCWComplex.Subcomplex.union E]
    exact Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j, h⟩, hy⟩⟩)
  · rintro ⟨hs, h⟩
    let I (n : ℕ) : Set (cell (univ : Set X) n) := {j | openCell n j ⊆ S}
    have hu : (⋃ (n : ℕ) (j : I n), openCell (C := (univ : Set X)) n j) = S := by
      apply subset_antisymm (iUnion₂_subset fun _ j ↦ j.2)
      intro x hx
      have hmem : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
        rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j, h n j ⟨x, hx, hj⟩⟩, hj⟩⟩
    let E : Subcomplex (univ : Set X) := ⟨S, I, hs, by simpa only [empty_union] using hu⟩
    exact ⟨E, rfl, fun F hF ↦ SetLike.coe_injective hF⟩

namespace RelCWComplex.Subcomplex

variable [T2Space X] [RelCWComplex C D]

-- A point of a subcomplex in an open cell forces the whole closed cell into it.
private theorem closedCell_of_mem (E : Subcomplex C) {n : ℕ} {j : cell C n} {x : X}
    (hxE : x ∈ E) (hxj : x ∈ openCell n j) : closedCell n j ⊆ E := by
  by_cases hj : j ∈ E.I n
  · exact E.closedCell_subset_of_mem hj
  · exact False.elim ((E.disjoint_openCell_subcomplex_of_notMem hj).notMem_of_mem_left hxj hxE)

-- Use the weak topology via the existing constructor: no closedness of an arbitrary union
-- of closed subsets is assumed.
private def fromCells (S : Set X) (hD : D ⊆ S) (hC : S ⊆ C)
    (hs : ∀ n (j : cell C n) (x : X), x ∈ S → x ∈ openCell n j → closedCell n j ⊆ S) :
    Subcomplex C := RelCWComplex.Subcomplex.mk' C S (fun n ↦ {j | ∃ x ∈ S, x ∈ openCell n j})
      (fun n j ↦ by obtain ⟨x, hx, hj⟩ := j.2; exact hs n j x hx hj) (by
        ext x; constructor
        · rintro (hd | h)
          · exact hD hd
          · obtain ⟨n, hn⟩ := mem_iUnion.mp h
            obtain ⟨j, hj⟩ := mem_iUnion.mp hn
            obtain ⟨z, hz, hcell⟩ := j.2
            exact hs n j z hz hcell (openCell_subset_closedCell n j.val hj)
        · intro hx
          have hc := hC hx
          rw [← union_iUnion_openCell_eq_complex (C := C)] at hc
          rcases hc with hd | hc
          · exact .inl hd
          · obtain ⟨n, hn⟩ := mem_iUnion.mp hc
            obtain ⟨j, hj⟩ := mem_iUnion.mp hn
            exact .inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨j, x, hx, hj⟩, hj⟩⟩))

private def joinFamily (F : Set (Subcomplex C)) : Subcomplex C :=
  fromCells (D ∪ ⋃ E ∈ F, (E : Set X)) subset_union_left
    (union_subset base_subset_complex (iUnion₂_subset fun E _ ↦ E.subset_complex)) (by
      intro n j x hx hj
      rcases hx with hd | hx
      · exact False.elim ((disjointBase n j).notMem_of_mem_left hj hd)
      · obtain ⟨E, hE⟩ := mem_iUnion.mp hx
        obtain ⟨hEF, hxE⟩ := mem_iUnion.mp hE
        exact (closedCell_of_mem E hxE hj).trans
          (fun y hy ↦ Or.inr (mem_iUnion.mpr ⟨E, mem_iUnion.mpr ⟨hEF, hy⟩⟩)))

private def meetFamily (F : Set (Subcomplex C)) : Subcomplex C :=
  fromCells (C ∩ ⋂ E ∈ F, (E : Set X)) (fun x hx ↦ ⟨base_subset_complex hx,
    mem_iInter₂.mpr fun E _ ↦ E.base_subset hx⟩) inter_subset_left (by
      intro n j x hx hj y hy
      exact ⟨closedCell_subset_complex n j hy, mem_iInter₂.mpr fun E hEF ↦
        closedCell_of_mem E (mem_iInter₂.mp hx.2 E hEF) hj hy⟩)

/-- **Lattice of subcomplexes.** Relative subcomplexes of a classical CW complex $C$ with base
$D$ in a Hausdorff space form a complete lattice under inclusion. The join of a family is its
union together with $D$; the meet is its intersection inside $C$. In particular an empty join
is $D$ and an empty meet is $C$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, p. 520, for the closure criterion for absolute subcomplexes and finite
unions in the proof of Proposition A.1. The arbitrary relative joins and meets are derived here. -/
@[no_expose] instance instCompleteLattice : CompleteLattice (Subcomplex C) := by
  let _ : SupSet (Subcomplex C) := ⟨joinFamily⟩
  have hs (F : Set (Subcomplex C)) : IsLUB F (sSup F) := by
    constructor
    · intro E hEF x hx
      change x ∈ D ∪ ⋃ B ∈ F, (B : Set X)
      exact Or.inr (mem_iUnion.mpr ⟨E, mem_iUnion.mpr ⟨hEF, hx⟩⟩)
    · intro E hE x hx
      change x ∈ D ∪ ⋃ B ∈ F, (B : Set X) at hx
      rcases hx with hd | hx
      · exact E.base_subset hd
      · obtain ⟨B, hB⟩ := mem_iUnion.mp hx; obtain ⟨hBF, hxB⟩ := mem_iUnion.mp hB
        exact hE hBF hxB
  exact { completeLatticeOfSup (Subcomplex C) hs with
    sInf := meetFamily
    isGLB_sInf := fun F ↦ ⟨fun E hEF x hx ↦ mem_iInter₂.mp hx.2 E hEF,
      fun E hE x hx ↦ ⟨E.subset_complex hx, mem_iInter₂.mpr fun B hBF ↦ hE hBF hx⟩⟩ }

@[simp] theorem coe_sSup (F : Set (Subcomplex C)) : (↑(sSup F) : Set X) =
    D ∪ ⋃ E ∈ F, (E : Set X) := by apply Set.ext; intro x; rfl

@[simp] theorem coe_sInf (F : Set (Subcomplex C)) : (↑(sInf F) : Set X) =
    C ∩ ⋂ E ∈ F, (E : Set X) := by apply Set.ext; intro x; rfl

@[simp] theorem coe_iSup {ι : Sort*} (F : ι → Subcomplex C) : (↑(⨆ i, F i) : Set X) =
    D ∪ ⋃ i, (F i : Set X) := by simp [iSup]

@[simp] theorem coe_iInf {ι : Sort*} (F : ι → Subcomplex C) : (↑(⨅ i, F i) : Set X) =
    C ∩ ⋂ i, (F i : Set X) := by simp [iInf]

@[simp] theorem coe_bot : (↑(⊥ : Subcomplex C) : Set X) = D := by
  rw [← sSup_empty, coe_sSup]; simp

@[simp] theorem coe_top : (↑(⊤ : Subcomplex C) : Set X) = C := by
  rw [← sInf_empty, coe_sInf]; simp

@[simp] theorem coe_sup (E F : Subcomplex C) : (↑(E ⊔ F) : Set X) = (E : Set X) ∪ F := by
  rw [← sSup_pair, coe_sSup]
  simp only [mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
  exact union_eq_right.mpr (E.base_subset.trans subset_union_left)

@[simp] theorem coe_inf (E F : Subcomplex C) : (↑(E ⊓ F) : Set X) = (E : Set X) ∩ F := by
  rw [← sInf_pair, coe_sInf]
  simp only [mem_insert_iff, mem_singleton_iff, iInter_iInter_eq_or_left, iInter_iInter_eq_left]
  exact inter_eq_right.mpr (inter_subset_left.trans E.subset_complex)

private def labels (E : Subcomplex C) : Set (Σ n, cell C n) := {i | i.2 ∈ E.I i.1}

private theorem finite_iff_labels (E : Subcomplex C) : RelCWComplex.Finite (E : Set X) ↔
    (labels E).Finite := by
  rw [RelCWComplex.finite_iff_finite_cells, ← Set.finite_coe_iff]
  let e : (Σ n, cell (E : Set X) n) ≃ labels E :=
    { toFun := fun ⟨n, i⟩ ↦ ⟨⟨n, i.val⟩, i.2⟩
      invFun := fun ⟨⟨n, i⟩, hi⟩ ↦ ⟨n, ⟨i, hi⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.finite_iff e

private theorem label_iff_center (E : Subcomplex C) (n : ℕ) (j : cell C n) :
    j ∈ E.I n ↔ map n j 0 ∈ E := by
  refine ⟨fun h ↦ E.openCell_subset_of_mem h (map_zero_mem_openCell n j), ?_⟩
  intro h; by_contra hn
  exact (E.disjoint_openCell_subcomplex_of_notMem hn).notMem_of_mem_left
    (map_zero_mem_openCell n j) h

/-- **A finite union of finite subcomplexes is finite.** For a finite family of subcomplexes
of a classical relative CW complex in a Hausdorff space, if each member has only finitely many
cells outside the base, their join also has only finitely many such cells. The family can be
empty, in which case the join has no added cells.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, proof of Proposition A.1, p. 520 (finite unions of finite absolute
subcomplexes). -/
theorem finite_sSup {F : Set (Subcomplex C)} (hF : F.Finite)
    (h : ∀ E ∈ F, RelCWComplex.Finite (E : Set X)) : RelCWComplex.Finite (↑(sSup F) : Set X) := by
  apply (finite_iff_labels _).mpr
  have he : labels (sSup F) = ⋃ E ∈ F, labels E := by
    ext ⟨n, j⟩; simp only [mem_iUnion, exists_prop]
    change j ∈ (sSup F).I n ↔ ∃ E ∈ F, j ∈ E.I n
    simp only [label_iff_center]
    change map n j 0 ∈ (↑(sSup F) : Set X) ↔ _
    have hn := (disjointBase n j).notMem_of_mem_left (map_zero_mem_openCell n j)
    simp [coe_sSup, hn]
  rw [he]; exact hF.biUnion (fun E hEF ↦ (finite_iff_labels E).mp (h E hEF))

end RelCWComplex.Subcomplex
end Topology
