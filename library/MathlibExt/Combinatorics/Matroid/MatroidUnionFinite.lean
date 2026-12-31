/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.SeparatePackingCovering
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import MathlibExt.Combinatorics.Matroid.MatroidUnion

/-!
# Matroid union on finite subsets

Given a finite family `M` of matroids on a common (possibly infinite) ground set `E`, we build a
finitary matroid `N` on `E` whose finite independent sets are precisely the finite sets covered
by independent sets chosen one from each `M i`. Finite augmentation is pulled back to the finite
ambient type `I ∪ J` and discharged by the finite matroid union `Matroid.finiteUnion`.
-/

namespace Matroid

open Set

private lemma familyCovering_subset {α ι : Type*} {M : ι → Matroid α} {I J : Set α}
    (hI : SeparatePackingCovering.FamilyCovering I M) (hJI : J ⊆ I) :
    SeparatePackingCovering.FamilyCovering J M := by
  rw [SeparatePackingCovering.familyCovering_iff] at hI ⊢
  obtain ⟨K, hK, hU⟩ := hI
  refine ⟨fun i => K i ∩ J, fun i => (hK i).subset inter_subset_left, ?_⟩
  ext x
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨i, _, hxJ⟩; exact hxJ
  · intro hxJ
    have : x ∈ ⋃ i, K i := hU.symm ▸ hJI hxJ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp this
    exact ⟨i, hxi, hxJ⟩

public section

/-- **Matroid union on finite subsets.** Given a finite family `M` of matroids with common
ground set `E`, there is a matroid `N` on `E` such that a finite set `I` is independent in `N`
exactly when it is union-independent: one can choose an independent set in each `M i` so that
their union is `I`. The chosen sets may overlap. The ground set need not be finite.

Source: References listed under *Matroid union* in ATLAS (`af_36b9c6f068810dac3fb46dce`,
Sources) (not read; unverified). The finitary extension via `IndepMatroid.ofFinitaryCardAugment`
and pullback to `Matroid.finiteUnion` on `I ∪ J` is derived here. -/
public theorem exists_union_on_finite_sets {α ι : Type*} [Finite ι]
    (M : ι → Matroid α) {E : Set α} (hE : ∀ i, (M i).E = E) :
    ∃ N : Matroid α, N.E = E ∧ ∀ I : Set α, I.Finite →
      (N.Indep I ↔ SeparatePackingCovering.FamilyCovering I M) := by
  let P (I : Set α) : Prop :=
    ∀ J ⊆ I, J.Finite → SeparatePackingCovering.FamilyCovering J M
  have hP_of_fin {I : Set α} (hIfin : I.Finite) :
      P I ↔ SeparatePackingCovering.FamilyCovering I M :=
    ⟨fun h => h I Subset.rfl hIfin,
     fun h J hJI _ => familyCovering_subset h hJI⟩
  have hP_empty : P ∅ := by
    intro J hJ _
    obtain rfl := subset_empty_iff.mp hJ
    rw [SeparatePackingCovering.familyCovering_iff]
    exact ⟨fun _ => ∅, fun i => (M i).empty_indep, by simp⟩
  have hP_subset {I J : Set α} (hJ : P J) (hIJ : I ⊆ J) : P I :=
    fun W hWI hWfin => hJ W (hWI.trans hIJ) hWfin
  have hP_ground (I : Set α) (hI : P I) : I ⊆ E := by
    intro x hx
    have hcov := hI {x} (singleton_subset_iff.mpr hx) (finite_singleton x)
    rw [SeparatePackingCovering.familyCovering_iff] at hcov
    obtain ⟨K, hK, hU⟩ := hcov
    have : x ∈ ⋃ i, K i := hU.symm ▸ mem_singleton x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp this
    exact (hE i) ▸ (hK i).subset_ground hxi
  have hP_aug {I J : Set α} (hI : P I) (hIfin : I.Finite)
      (hJ : P J) (hJfin : J.Finite) (hcard : I.ncard < J.ncard) :
      ∃ e ∈ J, e ∉ I ∧ P (insert e I) := by
    let S : Set α := I ∪ J
    have : Finite S := (hIfin.union hJfin).to_subtype
    let M' : ι → Matroid S := fun i => (M i).comap (Subtype.val : S → α)
    let U : Matroid S := finiteUnion M'
    have hU_iff (A : Set S) :
        U.Indep A ↔ SeparatePackingCovering.FamilyCovering (Subtype.val '' A) M := by
      rw [finiteUnion_indep_iff, SeparatePackingCovering.familyCovering_iff]
      constructor
      · rintro ⟨B, hB, rfl⟩
        refine ⟨fun i => Subtype.val '' B i,
          fun i => (comap_indep_iff.mp (hB i)).1, ?_⟩
        rw [image_iUnion]
      · rintro ⟨K, hK, hKU⟩
        have hK_sub (i : ι) : K i ⊆ Subtype.val '' A := by
          intro x hx
          exact hKU.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
        refine ⟨fun i => Subtype.val ⁻¹' K i, fun i => ?_, ?_⟩
        · rw [comap_indep_iff]
          refine ⟨?_, Subtype.val_injective.injOn⟩
          have himg : (Subtype.val : S → α) '' ((Subtype.val : S → α) ⁻¹' K i) = K i := by
            ext x
            simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right]
            refine ⟨fun ⟨_, hx⟩ => hx, fun hx => ?_⟩
            obtain ⟨y, _, rfl⟩ := hK_sub i hx
            exact ⟨y.2, hx⟩
          rw [himg]
          exact hK i
        · ext ⟨x, hxS⟩
          simp only [mem_iUnion, mem_preimage]
          constructor
          · intro hxA
            have : x ∈ ⋃ i, K i := hKU.symm ▸ ⟨⟨x, hxS⟩, hxA, rfl⟩
            exact mem_iUnion.mp this
          · rintro ⟨i, hxi⟩
            obtain ⟨⟨y, hyS⟩, hyA, hyx⟩ := hK_sub i hxi
            have : (⟨x, hxS⟩ : S) = ⟨y, hyS⟩ := Subtype.ext hyx.symm
            exact this ▸ hyA
    let I' : Set S := Subtype.val ⁻¹' I
    let J' : Set S := Subtype.val ⁻¹' J
    have himgI : Subtype.val '' I' = I := by
      ext x
      simp only [I', mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Or.inl hx, hx⟩⟩
    have himgJ : Subtype.val '' J' = J := by
      ext x
      simp only [J', mem_image, mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Or.inr hx, hx⟩⟩
    have hI' : U.Indep I' := (hU_iff I').mpr (himgI.symm ▸ (hP_of_fin hIfin).mp hI)
    have hJ' : U.Indep J' := (hU_iff J').mpr (himgJ.symm ▸ (hP_of_fin hJfin).mp hJ)
    have hncard_lt : I'.ncard < J'.ncard := by
      have h1 : I'.ncard = I.ncard := by
        rw [← himgI, ncard_image_of_injective _ Subtype.val_injective]
      have h2 : J'.ncard = J.ncard := by
        rw [← himgJ, ncard_image_of_injective _ Subtype.val_injective]
      omega
    have henc_lt : I'.encard < J'.encard := by
      rw [← (toFinite I').cast_ncard_eq, ← (toFinite J').cast_ncard_eq]
      exact_mod_cast hncard_lt
    obtain ⟨e, ⟨heJ', heI'⟩, hins⟩ := Indep.augment hI' hJ' henc_lt
    refine ⟨e.val, heJ', heI', (hP_of_fin (hIfin.insert e.val)).mpr ?_⟩
    have himg_ins : Subtype.val '' insert e I' = insert e.val I := by
      rw [image_insert_eq, himgI]
    exact himg_ins ▸ (hU_iff (insert e I')).mp hins
  let N : Matroid α :=
    (IndepMatroid.ofFinitaryCardAugment E P hP_empty
      (fun _ _ hJ hIJ => hP_subset hJ hIJ)
      (fun _ _ hI hIfin hJ hJfin hlt => hP_aug hI hIfin hJ hJfin hlt)
      (fun I hI J hJI hJfin => hI J hJI hJfin J Subset.rfl hJfin)
      hP_ground).matroid
  exact ⟨N, rfl, fun I hIfin => hP_of_fin hIfin⟩

end

end Matroid
