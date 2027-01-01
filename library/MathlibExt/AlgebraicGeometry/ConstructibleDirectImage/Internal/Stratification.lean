/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerverseSheaves
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf

/-!
# Stratifications from locally closed neighbourhoods

Let `P` be a property of subsets of a complex variety `X` which passes to smaller subsets, and
suppose that every scheme point of `X` belongs to a locally closed subset with the property `P`.
Then `X` has a finite partition into smooth locally closed subvarieties with the property `P`
(`exists_stratification_of_forall_isLocallyClosed`).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

variable (X : ComplexScheme) [IsComplexVariety X]

/- An open subset of a closed subset `Z` contains the image of a smooth piece which is open
in `Z`. -/
private theorem exists_smoothPiece_subset (Z : Closeds X.left) (O : X.left.Opens)
    (h : ((Z : Set X.left) ∩ O).Nonempty) :
    ∃ P : SmoothPiece X, (Set.range P.ι.left).Nonempty ∧
      ∃ O' : Set X.left, IsOpen O' ∧ O' ⊆ O ∧ Set.range P.ι.left = (Z : Set X.left) ∩ O' := by
  have := isNoetherian_left X
  let U : ComplexScheme := Over.mk (O.ι ≫ X.hom)
  have hU : IsComplexVariety U := by
    have : IsReduced U.left := inferInstanceAs (IsReduced O.toScheme)
    have : IsSeparated U.hom := inferInstanceAs (IsSeparated (O.ι ≫ X.hom))
    have : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (O.ι ≫ X.hom))
    have : QuasiCompact U.hom := inferInstanceAs (QuasiCompact (O.ι ≫ X.hom))
    exact IsComplexVariety.of_isReduced U
  let i : U ⟶ X := Over.homMk O.ι rfl
  let Z' : Closeds U.left := ⟨O.ι ⁻¹' Z, Z.isClosed.preimage O.ι.continuous⟩
  have hZ' : (Z' : Set U.left).Nonempty := by
    obtain ⟨x, hxZ, hxO⟩ := h
    exact ⟨⟨x, hxO⟩, hxZ⟩
  obtain ⟨P, hne, O', hO', hP⟩ := exists_smoothPiece U Z' hZ'
  have hr : Set.range (P.ι ≫ i).left = O.ι '' Set.range P.ι.left := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    rfl
  have := P.immersion
  refine ⟨⟨P.T, P.variety, P.ι ≫ i, inferInstanceAs (IsImmersion (P.ι.left ≫ O.ι)), P.smooth⟩,
    ?_, O.ι '' O', O.ι.isOpenEmbedding.isOpenMap _ hO', ?_, ?_⟩
  · change (Set.range (P.ι ≫ i).left).Nonempty
    rw [hr]
    exact hne.image _
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · change Set.range (P.ι ≫ i).left = _
    rw [hr, hP]
    exact Set.image_preimage_inter _ _ _

variable {X} {P : Set X.left → Prop} (hP : ∀ S T, S ⊆ T → P T → P S)
  (h : ∀ ξ : X.left, ∃ T, IsLocallyClosed T ∧ ξ ∈ T ∧ P T)

include hP h in
/- A nonempty closed subset has a nonempty relatively open subset with the property. -/
private theorem exists_open_property (Z : Closeds X.left) (hZ : (Z : Set X.left).Nonempty) :
    ∃ O : X.left.Opens, ((Z : Set X.left) ∩ O).Nonempty ∧ P ((Z : Set X.left) ∩ O) := by
  have := isNoetherian_left X
  obtain ⟨z, hz⟩ := hZ
  let C : Set (Z : Set X.left) := irreducibleComponent ⟨z, hz⟩
  obtain ⟨o, ho, ⟨w, hw⟩, hoC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C
      (irreducibleComponent_mem_irreducibleComponents _)
  obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.mp ho
  have hC : IsIrreducible (closure (Subtype.val '' C)) :=
    (isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn).closure
  have hξ := hC.isGenericPoint_genericPoint isClosed_closure
  set ξ := hC.genericPoint
  obtain ⟨_, ⟨O₁, C₁, hO₁, hC₁, rfl⟩, hξT, hPT⟩ := h ξ
  have hξO₂ : ξ ∈ O₂ := (hξ.mem_open_set_iff hO₂).mpr
    ⟨w, subset_closure ⟨w, hoC hw, rfl⟩, hw⟩
  have hξZ : ξ ∈ (Z : Set X.left) :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) Z.isClosed hξ.mem
  refine ⟨⟨O₁ ∩ O₂, hO₁.inter hO₂⟩, ⟨ξ, hξZ, hξT.1, hξO₂⟩, hP _ _ ?_ hPT⟩
  rintro x ⟨hxZ, hx₁, hx₂⟩
  refine ⟨hx₁, (hξ.mem_closed_set_iff hC₁).mp hξT.2 (subset_closure ?_)⟩
  exact ⟨⟨x, hxZ⟩, hoC hx₂, rfl⟩

include hP h in
/- Every closed subset is a finite disjoint union of images of smooth pieces with the
property. -/
private theorem exists_smoothPieces (Z : Closeds X.left) :
    ∃ (n : ℕ) (p : Fin n → SmoothPiece X),
      Pairwise (fun a b ↦ Disjoint (Set.range (p a).ι.left) (Set.range (p b).ι.left)) ∧
        (⋃ a, Set.range (p a).ι.left) = (Z : Set X.left) ∧
          ∀ a, P (Set.range (p a).ι.left) := by
  have := isNoetherian_left X
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  rcases (Z : Set X.left).eq_empty_or_nonempty with hZ | hZ
  · exact ⟨0, Fin.elim0, fun a ↦ a.elim0, by simp [hZ], fun a ↦ a.elim0⟩
  obtain ⟨O₀, hne₀, hP₀⟩ := exists_open_property hP h Z hZ
  obtain ⟨Q, hQne, O, hO, hOO₀, hQO⟩ := exists_smoothPiece_subset X Z O₀ hne₀
  let Z' : Closeds X.left := ⟨(Z : Set X.left) ∩ Oᶜ, Z.isClosed.inter hO.isClosed_compl⟩
  have hlt : Z' < Z := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ ?_
    obtain ⟨x, hx⟩ := hQne
    rw [hQO] at hx
    have hx' : x ∈ (Z' : Set X.left) := by rw [he]; exact hx.1
    exact hx'.2 hx.2
  obtain ⟨n, p, hp, hU, hPp⟩ := ih Z' hlt
  have hdisj (j : Fin n) : Disjoint (Set.range Q.ι.left) (Set.range (p j).ι.left) :=
    Set.disjoint_left.mpr fun x hx hx' ↦
      (hU.le (Set.mem_iUnion.mpr ⟨j, hx'⟩)).2 (hQO.subset hx).2
  refine ⟨n + 1, Fin.cons Q p, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact hdisj j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (hdisj i).symm
      | succ j => exact hp fun h ↦ hab (congrArg Fin.succ h)
  · ext x
    have hU' := Set.ext_iff.mp hU x
    simp only [Set.mem_iUnion] at hU'
    simp only [Set.mem_iUnion, Fin.exists_fin_succ]
    change (x ∈ Set.range Q.ι.left ∨ ∃ i, x ∈ Set.range (p i).ι.left) ↔ _
    rw [hU', hQO]
    change x ∈ (Z : Set X.left) ∩ O ∨ x ∈ (Z : Set X.left) ∩ Oᶜ ↔ x ∈ (Z : Set X.left)
    rw [← Set.mem_union, ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  · intro a
    induction a using Fin.cases with
    | zero => exact hP _ _ (hQO.le.trans (Set.inter_subset_inter_right _ hOO₀)) hP₀
    | succ j => exact hPp j

include hP h in
/-- If every scheme point of a complex variety belongs to a locally closed subset with a property
which passes to smaller subsets, then the variety has a finite partition into smooth locally
closed subvarieties with this property. -/
public theorem exists_stratification_of_forall_isLocallyClosed :
    ∃ S : AlgebraicStratification X, ∀ a, P (Set.range (S.inclusion a).left) := by
  obtain ⟨n, p, hp, hU, hPp⟩ := exists_smoothPieces hP h ⊤
  exact ⟨{
    count := n
    stratum a := (p a).T
    variety a := (p a).variety
    inclusion a := (p a).ι
    immersion a := (p a).immersion
    smooth a := (p a).smooth
    disjoint := hp
    cover := hU.trans Closeds.coe_top }, hPp⟩

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
