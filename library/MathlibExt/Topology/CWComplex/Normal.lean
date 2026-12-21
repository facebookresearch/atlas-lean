/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# CW complexes in Hausdorff spaces are normal

A CW complex in a Hausdorff space, with the subspace topology, is a normal space. Two disjoint
closed sets are separated by a real function built skeleton by skeleton: on each new cell the
values already fixed on the boundary sphere and on the two closed sets are extended over the
closed disk by the Tietze extension theorem.

## Main results

* `Topology.CWComplex.normalSpace`: a CW complex `C` in a Hausdorff space is a normal space.
* `Topology.CWComplex.normalSpace_of_univ`: a Hausdorff space with a CW structure on the whole
  space is normal.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Appendix, “Topology of Cell Complexes”, Proposition A.3, p. 522. Page numbers here are those of
  that edition.
-/

@[expose] public section

open Set Metric

namespace Topology

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

namespace RelCWComplex

/-- A function is continuous on a relative CW complex once it is continuous on the base and on
every closed cell. -/
private lemma continuousOn_of_continuousOn_closedCell [T2Space X] [RelCWComplex C D]
    {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hD : ContinuousOn f D)
    (hf : ∀ n (j : cell C n), ContinuousOn f (closedCell n j)) : ContinuousOn f C := by
  refine continuousOn_iff_isClosed.2 fun t ht ↦ ⟨C ∩ f ⁻¹' t, ?_, ?_⟩
  · refine (RelCWComplex.closed C _ inter_subset_left).2 ⟨fun n j ↦ ?_, ?_⟩
    · rw [inter_right_comm, inter_eq_right.2 (closedCell_subset_complex n j)]
      exact (hf n j).preimage_isClosed_of_isClosed isClosed_closedCell ht
    · rw [inter_right_comm, inter_eq_right.2 (base_subset_complex (C := C) (D := D))]
      exact hD.preimage_isClosed_of_isClosed (isClosedBase C) ht
  · ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto

end RelCWComplex

/-- A function is continuous on the image of a compact set once its composite with a map
continuous on that set is. -/
private lemma continuousOn_image_of_isCompact [T2Space X] {Z Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] {φ : Z → X} {s : Set Z} {g : X → Y} (hs : IsCompact s)
    (hφ : ContinuousOn φ s) (hg : ContinuousOn (g ∘ φ) s) : ContinuousOn g (φ '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht ↦ ?_
  obtain ⟨u, hu, hsu⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨φ '' (u ∩ s),
    ((hs.inter_left hu).image_of_continuousOn (hφ.mono inter_subset_right)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    have h : z ∈ (g ∘ φ) ⁻¹' t ∩ s := ⟨hx, hz⟩
    rw [hsu] at h
    exact ⟨⟨z, h, rfl⟩, z, hz, rfl⟩
  · rintro ⟨⟨z, hz, rfl⟩, -⟩
    have h : z ∈ (g ∘ φ) ⁻¹' t ∩ s := hsu ▸ hz
    exact ⟨h.1, z, h.2, rfl⟩

namespace CWComplex

open RelCWComplex

/-- Skeleta increase with their index. -/
private lemma skeletonLT_subset [T2Space X] [CWComplex C] {a b : ℕ∞} (h : a ≤ b) :
    (skeletonLT C a : Set X) ⊆ skeletonLT C b :=
  SetLike.coe_subset_coe.2 (skeletonLT_mono h)

/-- A real function on `S` that is continuous there, vanishes on `A ∩ S` and equals one on
`B ∩ S`. -/
private def SepOn (A B S : Set X) (g : X → ℝ) : Prop :=
  ContinuousOn g S ∧ (∀ x ∈ A ∩ S, g x = 0) ∧ (∀ x ∈ B ∩ S, g x = 1)

/-- A separating function on the cells of dimension less than `n` extends to the cells of
dimension less than `n + 1`. -/
private lemma exists_sepOn_succ [T2Space X] [CWComplex C] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) (g : X → ℝ)
    (hg : SepOn A B (skeletonLT C n) g) :
    ∃ g' : X → ℝ, SepOn A B (skeletonLT C (n + 1 : ℕ)) g' ∧ EqOn g' g (skeletonLT C n) := by
  classical
  obtain ⟨hgc, hgA, hgB⟩ := hg
  -- On each `n`-cell, extend the data on the boundary sphere and on `A`, `B` over the disk.
  have key (j : cell C n) : ∃ F : (Fin n → ℝ) → ℝ, Continuous F ∧
      (∀ y ∈ sphere (0 : Fin n → ℝ) 1, F y = g (map n j y)) ∧
      (∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n j y ∈ A → F y = 0) ∧
      (∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n j y ∈ B → F y = 1) := by
    set φ : (Fin n → ℝ) → X := ⇑(map n j)
    have hφ : ContinuousOn φ (closedBall 0 1) := continuousOn n j
    set SA := closedBall (0 : Fin n → ℝ) 1 ∩ φ ⁻¹' A
    set SB := closedBall (0 : Fin n → ℝ) 1 ∩ φ ⁻¹' B
    have hSA : IsClosed SA := hφ.preimage_isClosed_of_isClosed isClosed_closedBall hA
    have hSB : IsClosed SB := hφ.preimage_isClosed_of_isClosed isClosed_closedBall hB
    have hmaps : MapsTo φ (sphere 0 1) (skeletonLT C n) := fun y hy ↦
      cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩
    let k : (Fin n → ℝ) → ℝ := fun y ↦ if φ y ∈ A then 0 else if φ y ∈ B then 1 else g (φ y)
    have hkS : ∀ y ∈ sphere (0 : Fin n → ℝ) 1, k y = g (φ y) := by
      intro y hy
      simp only [k]
      split_ifs with h1 h2
      · exact (hgA _ ⟨h1, hmaps hy⟩).symm
      · exact (hgB _ ⟨h2, hmaps hy⟩).symm
      · rfl
    have hkA : ∀ y, φ y ∈ A → k y = 0 := fun y hy ↦ by simp [k, hy]
    have hkB : ∀ y, φ y ∈ B → k y = 1 := fun y hy ↦ by
      simp [k, hy, hAB.notMem_of_mem_right hy]
    have hk : ContinuousOn k (sphere 0 1 ∪ SA ∪ SB) := by
      refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
        isClosed_sphere hSA) ?_ (isClosed_sphere.union hSA) hSB
      · exact (hgc.comp (hφ.mono sphere_subset_closedBall) hmaps).congr hkS
      · exact continuousOn_const.congr fun y hy ↦ hkA y hy.2
      · exact continuousOn_const.congr fun y hy ↦ hkB y hy.2
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq
      ((isClosed_sphere.union hSA).union hSB) ⟨_, hk.domRestrict⟩
    have hGk : ∀ y ∈ sphere 0 1 ∪ SA ∪ SB, G y = k y := fun y hy ↦
      congrArg (fun f : C(↥(sphere 0 1 ∪ SA ∪ SB), ℝ) ↦ f ⟨y, hy⟩) hG
    refine ⟨G, G.continuous, fun y hy ↦ ?_, fun y hy hyA ↦ ?_, fun y hy hyB ↦ ?_⟩
    · rw [hGk y (.inl (.inl hy)), hkS y hy]
    · rw [hGk y (.inl (.inr ⟨hy, hyA⟩)), hkA y hyA]
    · rw [hGk y (.inr ⟨hy, hyB⟩), hkB y hyB]
  choose F hFc hFs hFA hFB using key
  let g' : X → ℝ := fun x ↦
    if h : ∃ j : cell C n, x ∈ openCell n j then F h.choose ((map n h.choose).symm x) else g x
  have hg'_skel : ∀ x ∈ (skeletonLT C n : Set X), g' x = g x := fun x hx ↦
    dite_eq_right_of_eq_false (eq_false fun ⟨_, hj⟩ ↦
      (disjoint_skeletonLT_openCell le_rfl).notMem_of_mem_left hx hj)
  have hg'_ball (j : cell C n) : ∀ y ∈ ball (0 : Fin n → ℝ) 1, g' (map n j y) = F j y := by
    intro y hy
    have hx : map n j y ∈ openCell n j := mem_image_of_mem _ hy
    have h : ∃ j' : cell C n, map n j y ∈ openCell n j' := ⟨j, hx⟩
    have hj : h.choose = j := by
      by_contra hne
      exact (disjoint_openCell_of_ne fun h' ↦ hne (sigma_mk_injective h')).notMem_of_mem_left
        h.choose_spec hx
    simp only [g', dite_eq_left_of_eq_true (eq_true h), hj]
    rw [(map n j).left_inv (by rwa [source_eq])]
  have hg'_closedBall (j : cell C n) :
      ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, g' (map n j y) = F j y := by
    intro y hy
    rw [← ball_union_sphere] at hy
    rcases hy with hy | hy
    · exact hg'_ball j y hy
    · rw [hg'_skel _ (cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩), hFs j y hy]
  -- A point of the next skeleton outside the current one lies in an `n`-cell.
  have hcell : ∀ x ∈ (skeletonLT C (n + 1 : ℕ) : Set X), x ∉ (skeletonLT C n : Set X) →
      ∃ j : cell C n, x ∈ openCell n j := by
    intro x hx hxn
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, hm, j, hxj⟩ := hx
    have hm' : m < n + 1 := by exact_mod_cast hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with hlt | rfl
    · refine absurd ?_ hxn
      have hle : ((m + 1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hlt
      exact skeletonLT_subset hle (by simpa using openCell_subset_skeletonLT m j hxj)
    · exact ⟨j, hxj⟩
  refine ⟨g', ⟨?_, ?_, ?_⟩, hg'_skel⟩
  · refine continuousOn_of_continuousOn_closedCell (C := (skeletonLT C (n + 1 : ℕ) : Set X))
      (D := ∅) (continuousOn_empty _) fun m j ↦ ?_
    rw [Subcomplex.closedCell_eq]
    obtain ⟨j, hj⟩ := j
    have hm : m < n + 1 := by
      have : (m : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by simpa [skeletonLT_I] using hj
      exact_mod_cast this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · have hsub : closedCell m j ⊆ (skeletonLT C n : Set X) := by
        have hle : ((m + 1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hlt
        intro x hx
        exact skeletonLT_subset hle (by simpa using closedCell_subset_skeletonLT m j hx)
      exact (hgc.mono hsub).congr fun x hx ↦ hg'_skel x (hsub hx)
    · exact continuousOn_image_of_isCompact (isCompact_closedBall 0 1) (continuousOn _ j)
        ((hFc j).continuousOn.congr fun y hy ↦ hg'_closedBall j y hy)
  · rintro x ⟨hxA, hx⟩
    by_cases hxn : x ∈ (skeletonLT C n : Set X)
    · rw [hg'_skel x hxn]
      exact hgA x ⟨hxA, hxn⟩
    · obtain ⟨j, y, hy, rfl⟩ := hcell x hx hxn
      rw [hg'_ball j y hy]
      exact hFA j y (ball_subset_closedBall hy) hxA
  · rintro x ⟨hxB, hx⟩
    by_cases hxn : x ∈ (skeletonLT C n : Set X)
    · rw [hg'_skel x hxn]
      exact hgB x ⟨hxB, hxn⟩
    · obtain ⟨j, y, hy, rfl⟩ := hcell x hx hxn
      rw [hg'_ball j y hy]
      exact hFB j y (ball_subset_closedBall hy) hxB

/-- The separating functions on the successive skeleta. -/
private noncomputable def sepSeq (C : Set X) [T2Space X] [CWComplex C] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    (n : ℕ) → {g : X → ℝ // SepOn A B (skeletonLT C n) g}
  | 0 => ⟨0, by simp [SepOn, CWComplex.skeletonLT_zero_eq_empty]⟩
  | n + 1 => ⟨(exists_sepOn_succ hA hB hAB n _ (sepSeq C hA hB hAB n).2).choose,
      (exists_sepOn_succ hA hB hAB n _ (sepSeq C hA hB hAB n).2).choose_spec.1⟩

/-- Two disjoint closed sets are separated by a real function continuous on the complex. -/
private lemma exists_continuousOn_sep [T2Space X] [CWComplex C] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : X → ℝ, ContinuousOn f C ∧ (∀ x ∈ A ∩ C, f x = 0) ∧ (∀ x ∈ B ∩ C, f x = 1) := by
  classical
  set g : ℕ → X → ℝ := fun n ↦ (sepSeq C hA hB hAB n).1
  have hg (n : ℕ) : SepOn A B (skeletonLT C n) (g n) := (sepSeq C hA hB hAB n).2
  have hstep (k : ℕ) : EqOn (g (k + 1)) (g k) (skeletonLT C k) :=
    (exists_sepOn_succ hA hB hAB k _ (sepSeq C hA hB hAB k).2).choose_spec.2
  have hmono (n k : ℕ) (hnk : n ≤ k) : EqOn (g k) (g n) (skeletonLT C n) := by
    induction k, hnk using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ k hnk ih =>
      intro x hx
      have hx' : x ∈ (skeletonLT C k : Set X) :=
        skeletonLT_subset (C := C) (by exact_mod_cast hnk) hx
      rw [hstep k hx', ih hx]
  have hmem : ∀ x ∈ C, ∃ n : ℕ, x ∈ (skeletonLT C n : Set X) := by
    intro x hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, j, hxj⟩ := hx
    exact ⟨m + 1, by simpa using openCell_subset_skeletonLT m j hxj⟩
  let f : X → ℝ := fun x ↦
    if h : ∃ n : ℕ, x ∈ (skeletonLT C n : Set X) then g (Nat.find h) x else 0
  have hf (n : ℕ) : EqOn f (g n) (skeletonLT C n) := by
    intro x hx
    have h : ∃ n : ℕ, x ∈ (skeletonLT C n : Set X) := ⟨n, hx⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true h)]
    exact (hmono _ _ (Nat.find_min' h hx) (Nat.find_spec h)).symm
  refine ⟨f, ?_, ?_, ?_⟩
  · refine continuousOn_of_continuousOn_closedCell (D := ∅) (continuousOn_empty _)
      fun m j ↦ ?_
    have hsub : closedCell m j ⊆ (skeletonLT C (m + 1 : ℕ) : Set X) := by
      simpa using closedCell_subset_skeletonLT m j
    exact ((hg (m + 1)).1.mono hsub).congr fun x hx ↦ hf (m + 1) (hsub hx)
  · rintro x ⟨hxA, hxC⟩
    obtain ⟨n, hn⟩ := hmem x hxC
    rw [hf n hn]
    exact (hg n).2.1 x ⟨hxA, hn⟩
  · rintro x ⟨hxB, hxC⟩
    obtain ⟨n, hn⟩ := hmem x hxC
    rw [hf n hn]
    exact (hg n).2.2 x ⟨hxB, hn⟩

/-- **CW complexes in Hausdorff spaces are normal.**
A CW complex $C$ in a Hausdorff space $X$, with the topology
induced from $X$, is a normal space: any two disjoint closed subsets of $C$ have disjoint open
neighbourhoods in $C$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition A.3, Appendix, "Topology of Cell Complexes", p. 522 (normality assertion); that
proposition also shows that a CW complex is Hausdorff, which is assumed here of the ambient space
$X$. -/
instance normalSpace [T2Space X] [CWComplex C] : NormalSpace C := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hC : IsClosed C := RelCWComplex.isClosed
  obtain ⟨f, hf, hfs, hft⟩ := exists_continuousOn_sep (C := C)
    (hC.isClosedMap_subtype_val s hs) (hC.isClosedMap_subtype_val t ht)
    ((disjoint_image_iff Subtype.val_injective).2 hst)
  have hφ : Continuous (C.domRestrict f) := hf.domRestrict
  refine ⟨C.domRestrict f ⁻¹' Iio (1 / 2), C.domRestrict f ⁻¹' Ioi (1 / 2),
    isOpen_Iio.preimage hφ, isOpen_Ioi.preimage hφ, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have h0 : f x = 0 := hfs x ⟨⟨x, hx, rfl⟩, x.2⟩
    simp only [mem_preimage, domRestrict_apply, mem_Iio, h0]
    norm_num
  · have h1 : f x = 1 := hft x ⟨⟨x, hx, rfl⟩, x.2⟩
    simp only [mem_preimage, domRestrict_apply, mem_Ioi, h1]
    norm_num
  · exact (disjoint_left.2 fun _ h₁ h₂ ↦ lt_asymm h₁ h₂).preimage _

/-- **Hausdorff spaces with a CW structure are normal.**
A Hausdorff space $X$ that is a CW complex (the cells cover
all of $X$) is a normal space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition A.3, Appendix, "Topology of Cell Complexes", p. 522 (normality assertion); that
proposition also shows that a CW complex is Hausdorff, which is assumed here. -/
theorem normalSpace_of_univ [T2Space X] [CWComplex (univ : Set X)] : NormalSpace X :=
  (Homeomorph.Set.univ X).symm.isClosedEmbedding.normalSpace

end CWComplex

end Topology
