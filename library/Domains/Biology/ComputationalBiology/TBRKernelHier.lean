/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# Parents and children in a binary hierarchy

In a binary hierarchy every member other than
the whole set has a smallest strict superset, its parent; members with at least two elements
have exactly two children and singletons none; parents have one strict superset fewer.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

variable {α : Type*} [DecidableEq α] {S₀ : Finset α} {H : Finset (Finset α)}

/- The strict supersets of `C` in `H`. -/
def supers (H : Finset (Finset α)) (C : Finset α) : Finset (Finset α) := H.filter (C ⊂ ·)

/- `D` is the parent of `C` in `H`: the smallest member strictly containing `C`. -/
def IsParentC (H : Finset (Finset α)) (C D : Finset α) : Prop :=
  D ∈ H ∧ C ⊂ D ∧ ∀ E ∈ H, C ⊂ E → D ⊆ E

theorem supers_chain (hH : IsBinaryHierarchy S₀ H) {C D E : Finset α} (hC : C ∈ H)
    (hD : D ∈ supers H C) (hE : E ∈ supers H C) : D ⊆ E ∨ E ⊆ D := by
  simp only [supers, Finset.mem_filter] at hD hE
  rcases hH.2.2.2.1 D hD.1 E hE.1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨x, hx⟩ := (hH.2.1 C hC).1
    exact absurd (hE.2.1 hx) (Finset.disjoint_left.mp h (hD.2.1 hx))

theorem exists_parentC (hH : IsBinaryHierarchy S₀ H) {C : Finset α} (hC : C ∈ H) (hne : C ≠ S₀) :
    ∃ D, IsParentC H C D := by
  have hS : S₀ ∈ supers H C := Finset.mem_filter.mpr ⟨hH.1,
    Finset.ssubset_iff_subset_ne.mpr ⟨(hH.2.1 C hC).2, hne⟩⟩
  obtain ⟨D, hD, hmin⟩ := (supers H C).exists_min_image Finset.card ⟨S₀, hS⟩
  refine ⟨D, (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2, fun E hE hCE => ?_⟩
  have hE' : E ∈ supers H C := Finset.mem_filter.mpr ⟨hE, hCE⟩
  rcases supers_chain hH hC hD hE' with h | h
  · exact h
  · have := hmin E hE'
    exact (Finset.eq_of_subset_of_card_le h this) ▸ le_rfl

omit [DecidableEq α] in
theorem IsParentC.unique {C D D' : Finset α} (h : IsParentC H C D) (h' : IsParentC H C D') :
    D = D' :=
  le_antisymm (h.2.2 D' h'.1 h'.2.1) (h'.2.2 D h.1 h.2.1)

omit [DecidableEq α] in
theorem not_ssubset_of_subset' {A B : Finset α} (h : A ⊆ B) (h' : B ⊂ A) : False :=
  (Finset.ssubset_iff_subset_ne.mp h').2 (le_antisymm h'.1 h)

theorem not_isParentC_whole (hH : IsBinaryHierarchy S₀ H) {D : Finset α} :
    ¬ IsParentC H S₀ D := by
  rintro ⟨hD, hlt, -⟩
  exact not_ssubset_of_subset' (hH.2.1 D hD).2 hlt

/- One strict superset fewer at the parent. -/
theorem card_supers_parent {C D : Finset α}
    (h : IsParentC H C D) : (supers H D).card + 1 = (supers H C).card := by
  have he : supers H C = insert D (supers H D) := by
    ext E
    simp only [supers, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hE, hCE⟩
      by_cases hDE : D = E
      · exact Or.inl hDE.symm
      · exact Or.inr ⟨hE, Finset.ssubset_iff_subset_ne.mpr ⟨h.2.2 E hE hCE, hDE⟩⟩
    · rintro (rfl | ⟨hE, hDE⟩)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨hE, h.2.1.trans hDE⟩
  rw [he, Finset.card_insert_of_notMem]
  simp [supers]

open Classical in
/- The children of `C`: the members whose parent is `C`. -/
theorem children_eq (hH : IsBinaryHierarchy S₀ H) {C D₁ D₂ : Finset α} (hC : C ∈ H)
    (h₁ : D₁ ∈ H) (h₂ : D₂ ∈ H) (hd : Disjoint D₁ D₂) (hu : D₁ ∪ D₂ = C) :
    H.filter (fun E => IsParentC H E C) = {D₁, D₂} := by
  have hne₁ := (hH.2.1 D₁ h₁).1
  have hne₂ := (hH.2.1 D₂ h₂).1
  have hlt₁ : D₁ ⊂ C := by
    rw [← hu]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun e => ?_⟩
    obtain ⟨y, hy⟩ := hne₂
    have : y ∈ D₁ := e ▸ Finset.mem_union_right _ hy
    exact Finset.disjoint_left.mp hd this hy
  have hlt₂ : D₂ ⊂ C := by
    rw [← hu]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun e => ?_⟩
    obtain ⟨y, hy⟩ := hne₁
    have : y ∈ D₂ := e ▸ Finset.mem_union_left _ hy
    exact Finset.disjoint_left.mp hd hy this
  -- a member strictly containing a part contains the whole
  have up : ∀ {D D'}, D ∈ H → D' ∈ H → Disjoint D D' → D ∪ D' = C → D.Nonempty → D'.Nonempty →
      ∀ E ∈ H, D ⊂ E → C ⊆ E := by
    intro D D' hD hD' hdd hdu hn hn' E hE hDE
    rcases hH.2.2.2.1 E hE D' hD' with h | h | h
    · -- E ⊆ D': impossible since D ⊆ E and D, D' disjoint nonempty
      obtain ⟨y, hy⟩ := hn
      exact absurd (h (hDE.1 hy)) (Finset.disjoint_left.mp hdd hy)
    · rw [← hdu]
      exact Finset.union_subset hDE.1 h
    · -- E disjoint from D' and E ⊋ D: then E ⊆ ... use E vs C
      exfalso
      obtain ⟨z, hzE, hzD⟩ := Finset.exists_of_ssubset hDE
      rcases hH.2.2.2.1 E hE C hC with h' | h' | h'
      · have : z ∈ C := h' hzE
        rw [← hdu] at this
        rcases Finset.mem_union.mp this with h'' | h''
        · exact hzD h''
        · exact Finset.disjoint_left.mp h hzE h''
      · obtain ⟨y, hy⟩ := hn'
        have : y ∈ C := hdu ▸ Finset.mem_union_right _ hy
        exact Finset.disjoint_left.mp h (h' this) hy
      · obtain ⟨y, hy⟩ := hn
        exact Finset.disjoint_left.mp h' (hDE.1 hy) (hdu ▸ Finset.mem_union_left _ hy)
  ext E
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hP⟩
    have hEC := hP.2.1
    have hsub : E ⊆ D₁ ∪ D₂ := hu ▸ hEC.1
    rcases hH.2.2.2.1 E hE D₁ h₁ with h | h | h
    · by_cases he : E = D₁
      · exact Or.inl he
      · exfalso
        have := hP.2.2 D₁ h₁ (Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩)
        exact not_ssubset_of_subset' this hlt₁
    · rcases hH.2.2.2.1 E hE D₂ h₂ with h' | h' | h'
      · exfalso
        obtain ⟨y, hy⟩ := hne₁
        exact Finset.disjoint_left.mp hd hy (h' (h hy))
      · exfalso
        exact (Finset.ssubset_iff_subset_ne.mp hEC).2
          (le_antisymm hEC.1 (hu ▸ Finset.union_subset h h'))
      · left
        have hED : E ⊆ D₁ := fun z hz => (Finset.mem_union.mp (hsub hz)).resolve_right
          (Finset.disjoint_left.mp h' hz)
        exact le_antisymm hED h
    · right
      have hED : E ⊆ D₂ := fun z hz => (Finset.mem_union.mp (hsub hz)).resolve_left
        (Finset.disjoint_left.mp h hz)
      by_contra he
      have := hP.2.2 D₂ h₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hED, he⟩)
      exact not_ssubset_of_subset' this hlt₂
  · rintro (rfl | rfl)
    · exact ⟨h₁, hC, hlt₁, up h₁ h₂ hd hu hne₁ hne₂⟩
    · refine ⟨h₂, hC, hlt₂, up h₂ h₁ hd.symm (by rw [Finset.union_comm]; exact hu) hne₂ hne₁⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
