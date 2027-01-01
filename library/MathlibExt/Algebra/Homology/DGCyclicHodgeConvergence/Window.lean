/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Tail
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotient
import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeZeroSource

/-!
# Image quotients on the native page

The cokernel presentation of the page and the exact sequence attached to the
last two intervals identify a page term with the quotient of nested images.
When the leftmost term of the diagram is zero in every degree, the right
inclusion into each mapping cone identifies these images with images of
ordinary cohomology maps.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits ComposableArrows Opposite HomologicalComplex
open MathlibExt.HomologicalAlgebra.FilteredCochainSpectralSequence
open MathlibExt.CategoryTheory.DGModelContracts
open DGCyclicMixedModels DGCyclicHodgeModels

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)

section Intervals

variable (Y : Abelian.SpectralObject (ModuleCat.{u} k) (OrderDual ℤ))
  {a b c d : OrderDual ℤ} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (n : ℤ)

/-- Extend an interval on the right and take its map in degree `n`. -/
abbrev extendRight :=
  (Y.H n).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)

/-- The interval term is the cokernel of the inclusion between the images
ending at the fourth vertex, by `cokernelSequenceE_exact` and `imageQuotientBiprodIso`. -/
def intervalIso :
    Y.E f g h (n - 1) n (n + 1) ≅
      cokernel (imageCompMap (extendRight Y f g n) (extendRight Y (f ≫ g) h n)) := by
  have exactE := Y.cokernelSequenceE_exact f g h (f ≫ g) rfl (n - 1) n (n + 1)
  let S := Y.cokernelSequenceE f g h (f ≫ g) rfl (n - 1) n (n + 1)
  have : Epi S.g := by unfold S; infer_instance
  let t : S.X₃ ≅ cokernel S.f :=
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) exactE.gIsCokernel).symm
  exact t ≪≫ imageQuotientBiprodIso (extendRight Y f g n) (Y.δ (f ≫ g) h (n - 1) n)
    (extendRight Y (f ≫ g) h n)
    (Y.zero₁ _ _ _ rfl _ _) (Y.exact₁ _ _ _ rfl _ _)

end Intervals

/-- The image quotient on the four indices of the given cohomological page. -/
def pageWindow (p q r : ℤ) (hr : 1 ≤ r) :
    ((hodgeSpectralSequence H).page r hr).X (p, q) ≅
    cokernel (imageCompMap
      (extendRight (cohomologicalSpectralObject H.filtered)
        (homOfLE (coreE1.le₀₁ r (p, q) hr)) (homOfLE (coreE1.le₁₂ (p, q))) (p + q))
      (extendRight (cohomologicalSpectralObject H.filtered)
        (homOfLE (coreE1.le₀₁ r (p, q) hr) ≫ homOfLE (coreE1.le₁₂ (p, q)))
        (homOfLE (coreE1.le₂₃ r (p, q) hr)) (p + q))) :=
  (cohomologicalSpectralObject H.filtered).spectralSequencePageXIso coreE1 r hr (p, q)
    _ _ _ _ rfl rfl rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl ≪≫
    intervalIso _ _ _ _ (p + q)

open CochainComplex

variable {a b c : OrderDual ℤ}

/-- The diagram underlying the cone spectral object, indexed by the dual order. -/
abbrev diagram := dualToOpposite ⋙ H.filtered.filtration.diagram

/-- The right inclusion into a cone, on homology, expressed in the homotopy
category coordinates of the spectral object by `homologyFunctorFactors`. -/
def rightEdge (f : a ⟶ b) (n : ℤ) :
    ((diagram H).obj b).homology n ⟶
      ((cohomologicalSpectralObject H.filtered).H n).obj (mk₁ f) :=
  homologyMap (mappingCone.inr ((diagram H).map f)) n ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat k) (.up ℤ) n).inv.app _

/-- When the common source has positive decreasing index, the map from the
right endpoint to interval cohomology is invertible in every degree,
using the inverse `mappingConeZeroSourceDesc` on complexes. -/
lemma rightEdge_iso (f : a ⟶ b) (n : ℤ) (ha : 0 < OrderDual.ofDual a) :
    IsIso (rightEdge H f n) := by
  have h : IsZero ((diagram H).obj a) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.Hom.ext
    funext i
    exact (step_vanish H ha i).eq_of_src _ _
  have : IsIso (mappingCone.inr ((diagram H).map f)) :=
    ⟨mappingConeZeroSourceDesc _ h, mappingCone_inr_comp_zeroSourceDesc _ h,
      mappingConeZeroSourceDesc_comp_inr _ h⟩
  unfold rightEdge
  infer_instance

private lemma cone_square (f : a ⟶ b) (g : b ⟶ c) :
    mappingCone.inr ((diagram H).map f) ≫
      ((diagram H).mapComposableArrows 1 ⋙ HomotopyCategory.composableArrowsFunctor
        (ModuleCat k)).map (twoδ₂Toδ₁ f g (f ≫ g) rfl) =
    (diagram H).map g ≫ mappingCone.inr ((diagram H).map (f ≫ g)) := by
  let t := (diagram H).mapComposableArrows 1 |>.map (twoδ₂Toδ₁ f g (f ≫ g) rfl)
  change mappingCone.inr ((diagram H).map f) ≫ mappingCone.map _ _ (t.app 0) (t.app 1)
    (ComposableArrows.naturality' t 0 1) = _
  rw [mappingCone.map, mappingCone.inr_desc]
  rfl

/-- The cone maps for fixed first vertex carry the right inclusions to the
maps from the given filtration diagram. -/
lemma rightEdge_natural (f : a ⟶ b) (g : b ⟶ c) (n : ℤ) :
    rightEdge H f n ≫ extendRight (cohomologicalSpectralObject H.filtered) f g n =
      homologyMap ((diagram H).map g) n ≫ rightEdge H (f ≫ g) n := by
  let F := homologyFunctor (ModuleCat k) (.up ℤ) n
  let e := HomotopyCategory.homologyFunctorFactors (ModuleCat k) (.up ℤ) n
  let t := ((diagram H).mapComposableArrows 1 ⋙
    HomotopyCategory.composableArrowsFunctor (ModuleCat k)).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)
  change (F.map (mappingCone.inr ((diagram H).map f)) ≫ e.inv.app _) ≫
      (HomotopyCategory.quotient _ _ ⋙ HomotopyCategory.homologyFunctor _ _ n).map t =
    F.map ((diagram H).map g) ≫ F.map (mappingCone.inr ((diagram H).map (f ≫ g))) ≫ e.inv.app _
  rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, ← Category.assoc,
    ← F.map_comp, ← F.map_comp, cone_square]
  rfl

/-- The filtration transitions commute with the maps to the specified polynomial complex. -/
lemma transition_into (f : a ⟶ b) (n : ℤ) :
    homologyMap ((diagram H).map f) n ≫ homologyMap (into H (OrderDual.ofDual b)) n =
      homologyMap (into H (OrderDual.ofDual a)) n := by
  rw [← homologyMap_comp]
  have e := H.filtered.filtration.ι.naturality (dualToOpposite.map f)
  erw [Functor.const_obj_map, Category.comp_id] at e
  unfold into
  rw [← Category.assoc]
  exact congrArg (fun g ↦ homologyMap (g ≫ H.baseIso.hom) n) e

/-- At a vanishing left endpoint, use the inverse right inclusion to map an
interval to the polynomial complex on cohomology. -/
def fromInterval (f : a ⟶ b) (ha : 0 < OrderDual.ofDual a) (n : ℤ) :
    ((cohomologicalSpectralObject H.filtered).H n).obj (mk₁ f) ⟶ C.complex.homology n :=
  let _ := rightEdge_iso H f n ha
  inv (rightEdge H f n) ≫ homologyMap (into H (OrderDual.ofDual b)) n

/-- At a vanishing left endpoint, applying the right inclusion followed by
the interval map gives exactly the specified inclusion on cohomology. -/
lemma edge_fromInterval (f : a ⟶ b) (ha : 0 < OrderDual.ofDual a) (n : ℤ) :
    rightEdge H f n ≫ fromInterval H f ha n =
      homologyMap (into H (OrderDual.ofDual b)) n := by
  have := rightEdge_iso H f n ha
  unfold fromInterval
  rw [IsIso.hom_inv_id_assoc]

/-- Extending the interval to the right does not change its cohomology map
to the ambient polynomial complex when the left endpoint vanishes. -/
lemma extend_fromInterval (f : a ⟶ b) (g : b ⟶ c) (ha : 0 < OrderDual.ofDual a) (n : ℤ) :
    extendRight (cohomologicalSpectralObject H.filtered) f g n ≫
      fromInterval H (f ≫ g) ha n = fromInterval H f ha n := by
  have := rightEdge_iso H f n ha
  apply (cancel_epi (rightEdge H f n)).mp
  rw [← Category.assoc, rightEdge_natural, Category.assoc, edge_fromInterval,
    edge_fromInterval, transition_into]

/-- The interval map to the ambient cohomology is invertible if the
right endpoint already computes it and the left endpoint vanishes. -/
lemma fromInterval_iso (f : a ⟶ b) (ha : 0 < OrderDual.ofDual a) (n : ℤ)
    (h : IsIso (homologyMap (into H (OrderDual.ofDual b)) n)) :
    IsIso (fromInterval H f ha n) := by
  have := rightEdge_iso H f n ha
  unfold fromInterval
  infer_instance

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
