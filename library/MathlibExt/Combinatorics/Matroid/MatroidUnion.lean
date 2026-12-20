/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Sum
import MathlibExt.Combinatorics.Matroid.Rado

/-!
# Matroid union

We construct the union of a finite family of matroids on a common finite ambient type. In the
tagged direct sum, Rado's theorem tests whether one can choose an independent representative
above each element. Augmentation follows by combining tight subsets in this test.

Reference: Chandra Chekuri, *Combinatorial Optimization*,
[Lecture 19, §1, Theorem 6](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture19.pdf).
-/

open Set

namespace Matroid

variable {ι α : Type*} (M : ι → Matroid α)

private noncomputable def fiberRank (X : Set α) : ℕ∞ :=
  (Matroid.sum' M).eRk (Prod.snd ⁻¹' X)

private lemma fiberRank_mono : Monotone (fiberRank M) :=
  fun _ _ h ↦ (Matroid.sum' M).eRk_mono (preimage_mono h)

private lemma fiberRank_submod (X Y : Set α) :
    fiberRank M (X ∩ Y) + fiberRank M (X ∪ Y) ≤ fiberRank M X + fiberRank M Y := by
  simpa only [fiberRank, preimage_inter, preimage_union] using
    (Matroid.sum' M).eRk_submod (Prod.snd ⁻¹' X) (Prod.snd ⁻¹' Y)

variable [Finite ι] [Finite α]

private def unionIndependent (X : Set α) : Prop :=
  ∀ Y ⊆ X, Y.encard ≤ fiberRank M Y

private lemma unionIndependent_iff (X : Set α) :
    unionIndependent M X ↔ ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ X = ⋃ i, I i := by
  classical
  constructor
  · intro hX
    -- The index of each fiber is the element that its representative must project to.
    let A : X → Set (ι × α) := fun x ↦ Prod.snd ⁻¹' {x.val}
    obtain ⟨f, -, hf, hind⟩ :=
      (MathlibExt.Combinatorics.Matroid.RadoWanted.rado_matroidal_marriage'
        (M := Matroid.sum' M) A).mpr (by
          intro F
          have hF : Subtype.val '' (F : Set X) ⊆ X := by
            rintro _ ⟨x, -, rfl⟩
            exact x.property
          have hfib : (⋃ x ∈ F, A x) = Prod.snd ⁻¹' (Subtype.val '' (F : Set X)) := by
            ext p
            simp only [A, mem_iUnion, mem_preimage, mem_singleton_iff, mem_image, Finset.mem_coe]
            exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨x, hx, hp.symm⟩, fun ⟨x, hx, hp⟩ ↦ ⟨x, hx, hp.symm⟩⟩
          have hr := hX _ hF
          rwa [Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard, fiberRank,
            ← hfib] at hr)
    refine ⟨fun i ↦ Prod.mk i ⁻¹' range f, sum'_indep_iff.mp hind, ?_⟩
    ext x
    simp only [mem_iUnion, mem_preimage, mem_range]
    constructor
    · intro hx
      let y : X := ⟨x, hx⟩
      exact ⟨(f y).1, y, Prod.ext rfl (hf y)⟩
    · rintro ⟨i, y, hy⟩
      have heq : x = y.val := (congrArg Prod.snd hy).symm.trans (hf y)
      exact heq.symm ▸ y.property
  · rintro ⟨I, hI, rfl⟩ Y hY
    -- Keeping all tags is harmless here: projection can only decrease cardinality.
    let T : Set (ι × α) := {p | p.2 ∈ Y ∧ p.2 ∈ I p.1}
    have hT : (Matroid.sum' M).Indep T :=
      sum'_indep_iff.mpr fun i ↦ (hI i).subset fun _ hp ↦ hp.2
    have hproj : Prod.snd '' T = Y := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp.1
      · intro hy
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hY hy)
        exact ⟨(i, y), ⟨hy, hi⟩, rfl⟩
    have hprojSub : T ⊆ Prod.snd ⁻¹' Y := fun _ hp ↦ hp.1
    calc
      Y.encard = (Prod.snd '' T).encard := congrArg encard hproj.symm
      _ ≤ T.encard := encard_image_le Prod.snd T
      _ ≤ fiberRank M Y := hT.encard_le_eRk_of_subset hprojSub

-- Tight subsets of an independent set are closed under union.
omit [Finite ι] in
private lemma tight_union {I X Y : Set α} (hI : unionIndependent M I)
    (hX : X ⊆ I) (hY : Y ⊆ I)
    (htX : fiberRank M X = X.encard) (htY : fiberRank M Y = Y.encard) :
    fiberRank M (X ∪ Y) = (X ∪ Y).encard := by
  refine le_antisymm ?_ (hI _ (union_subset hX hY))
  have hi : (X ∩ Y).encard ≤ fiberRank M (X ∩ Y) := hI (X ∩ Y) (inter_subset_left.trans hX)
  have hle : fiberRank M (X ∪ Y) + (X ∩ Y).encard ≤ (X ∪ Y).encard + (X ∩ Y).encard :=
    calc
      _ ≤ fiberRank M (X ∪ Y) + fiberRank M (X ∩ Y) := add_le_add le_rfl hi
      _ ≤ fiberRank M X + fiberRank M Y :=
        (add_comm _ _).le.trans (fiberRank_submod M X Y)
      _ = _ := by rw [htX, htY, encard_union_add_encard_inter]
  exact (ENat.add_le_add_iff_right (toFinite (X ∩ Y)).encard_lt_top.ne).mp hle

omit [Finite ι] in
private lemma exists_tight_blocker {I : Set α} {e : α} (hI : unionIndependent M I)
    (h : ¬ unionIndependent M (insert e I)) :
    ∃ T ⊆ I, fiberRank M T = T.encard ∧ fiberRank M (insert e T) = fiberRank M T := by
  simp only [unionIndependent, not_forall, not_le] at h
  obtain ⟨W, hWI, hW⟩ := h
  have heW : e ∈ W := by
    by_contra hn
    have hs : W ⊆ I := fun x hx ↦ (mem_insert_iff.mp (hWI hx)).resolve_left
      (fun hxe ↦ hn (hxe ▸ hx))
    exact hW.not_ge (hI _ hs)
  let T := W \ {e}
  have hT : T ⊆ I := fun x hx ↦ (mem_insert_iff.mp (hWI hx.1)).resolve_left hx.2
  have ht : e ∉ T := by simp [T]
  have hWT : insert e T = W := by
    change insert e (W \ {e}) = W
    rw [insert_sdiff_singleton, insert_eq_of_mem heW]
  rw [← hWT, encard_insert_of_notMem ht] at hW
  have hle : fiberRank M (insert e T) ≤ T.encard := le_of_not_gt fun hl ↦
    hW.not_ge ((ENat.add_one_le_iff (toFinite T).encard_lt_top.ne).2 hl)
  have hmono := fiberRank_mono M (subset_insert e T)
  have heq : fiberRank M T = T.encard := (hmono.trans hle).antisymm (hI _ hT)
  exact ⟨T, hT, heq, hmono.antisymm' (hle.trans_eq heq.symm)⟩

-- A blocked insertion stays blocked when its tight witness is enlarged within `I`.
private lemma fiberRank_insert_le_of_blocker {I T U : Set α} {e : α}
    (he : e ∉ I) (hTU : T ⊆ U) (hUI : U ⊆ I)
    (h : fiberRank M (insert e T) = fiberRank M T) :
    fiberRank M (insert e U) ≤ fiberRank M U := by
  have hi : U ∩ insert e T = T := by
    apply subset_antisymm ?_ (subset_inter hTU (subset_insert _ _))
    exact fun x hx ↦ (mem_insert_iff.mp hx.2).resolve_left (fun heq ↦ he (heq ▸ hUI hx.1))
  have hu : U ∪ insert e T = insert e U := by
    rw [union_comm, insert_union, union_eq_self_of_subset_left hTU]
  have hr := fiberRank_submod M U (insert e T)
  rw [hi, hu, h, add_comm (fiberRank M U)] at hr
  have hfin : fiberRank M T ≠ ⊤ :=
    ((Matroid.sum' M).eRk_le_encard _ |>.trans_lt
      (toFinite (Prod.snd ⁻¹' T : Set (ι × α))).encard_lt_top).ne
  exact (ENat.add_le_add_iff_left hfin).mp hr

private lemma unionIndependent_augment {I J : Set α} (hI : unionIndependent M I)
    (hJ : unionIndependent M J) (hIJ : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ unionIndependent M (insert e I) := by
  classical
  by_contra! h
  -- Collect every tight subset of `I`, so one tight set contains all the blockers.
  let S : Set (Set α) := {T | T ⊆ I ∧ fiberRank M T = T.encard}
  have hS (F : Set (Set α)) (hF : F ⊆ S) :
      ⋃₀ F ⊆ I ∧ fiberRank M (⋃₀ F) = (⋃₀ F).encard := by
    induction F, toFinite F using Set.Finite.induction_on with
    | empty => simp [fiberRank]
    | @insert T F _ _ ih =>
      obtain ⟨hT, ht⟩ := hF (mem_insert T F)
      obtain ⟨hF', hf⟩ := ih ((subset_insert T F).trans hF)
      rw [sUnion_insert]
      exact ⟨union_subset hT hF', tight_union M hI hT hF' ht hf⟩
  let U := ⋃₀ S
  have hU := hS S Subset.rfl
  have hins (e : α) (he : e ∈ J \ I) : fiberRank M (insert e U) ≤ fiberRank M U := by
    obtain ⟨T, hT, ht, hblock⟩ := exists_tight_blocker M hI (h e he.1 he.2)
    exact fiberRank_insert_le_of_blocker M he.2 (subset_sUnion_of_mem (show T ∈ S from ⟨hT, ht⟩))
      hU.1 hblock
  have hr : fiberRank M (U ∪ (J \ I)) = fiberRank M U := by
    symm
    apply (Matroid.sum' M).eRk_eq_of_eRk_insert_le_forall (preimage_mono subset_union_left)
    intro p hp
    have hpe : p.2 ∈ J \ I := (show p.2 ∈ U ∨ p.2 ∈ J \ I from hp.1).resolve_left hp.2
    refine ((Matroid.sum' M).eRk_mono ?_).trans (hins p.2 hpe)
    exact insert_subset (mem_insert _ _) (preimage_mono (subset_insert _ _))
  have hz : (J \ I) ∪ (U ∩ J) ⊆ J := union_subset sdiff_subset inter_subset_right
  have hz' : (J \ I) ∪ (U ∩ J) ⊆ U ∪ (J \ I) := union_subset subset_union_right
    (inter_subset_left.trans subset_union_left)
  have hd : Disjoint (J \ I) (U ∩ J) := disjoint_left.mpr fun _ hx hy ↦ hx.2 (hU.1 hy.1)
  have hc := (hJ _ hz).trans ((fiberRank_mono M hz').trans_eq (hr.trans hU.2))
  rw [encard_union_eq hd, ← encard_sdiff_add_encard_inter U J] at hc
  have hle := (ENat.add_le_add_iff_right (toFinite (U ∩ J)).encard_lt_top.ne).mp hc
  have hlt : I.encard < J.encard := by
    rw [← (toFinite I).cast_ncard_eq, ← (toFinite J).cast_ncard_eq]
    exact_mod_cast hIJ
  exact (encard_lt_encard_iff_encard_sdiff_lt_encard_sdiff (toFinite (I ∩ J))).mp hlt |>.not_ge
    (hle.trans (encard_mono (sdiff_subset_sdiff_left hU.1)))

public section

/-- The **matroid union** of a finite family of matroids on a common finite ambient type. Its
independent sets are the unions of independent sets chosen in the constituent matroids, and its
ground set is the union of their ground sets. The empty family therefore has empty ground. -/
noncomputable def finiteUnion : Matroid α :=
  (IndepMatroid.ofFinite (E := ⋃ i, (M i).E) (toFinite _) (unionIndependent M)
    (by simp [unionIndependent, fiberRank])
    (fun {_ _} hJ hIJ _ hY ↦ hJ _ (hY.trans hIJ))
    (fun {_ _} hI hJ hIJ ↦ unionIndependent_augment M hI hJ hIJ)
    (by
      intro X hX x hx
      obtain ⟨I, hI, hEq⟩ := (unionIndependent_iff M X).mp hX
      rw [hEq, mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      exact mem_iUnion.mpr ⟨i, (hI i).subset_ground hi⟩)).matroid

/-- The ground of the matroid union is exactly the union of the constituent grounds. -/
@[simp] lemma finiteUnion_ground : (finiteUnion M).E = ⋃ i, (M i).E := by
  unfold finiteUnion
  rfl

/-- A set is independent in the matroid union if and only if it is the union of independent sets
from the constituent matroids. These witnesses need not be disjoint. -/
lemma finiteUnion_indep_iff {X : Set α} :
    (finiteUnion M).Indep X ↔ ∃ I : ι → Set α, (∀ i, (M i).Indep (I i)) ∧ X = ⋃ i, I i := by
  unfold finiteUnion
  exact unionIndependent_iff M X

end -- public section

end Matroid
