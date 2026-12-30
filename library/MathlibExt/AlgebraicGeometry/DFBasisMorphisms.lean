/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFGeneratorSquare
public import MathlibExt.AlgebraicGeometry.DenominatorRootFamilies

/-!
# Action of structure morphisms on presentations

A structure morphism changes the frame by its source comparison map. Since this map
commutes with changes of chart, it preserves ratios and the coordinates of the section.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {a b c : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}
  {P Q : Neighborhood ((p ≫ V.hom) ≫ f)}

open TestSection CoherentCurveLinearSeries GeometricHiggsFamilies
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons

open DenominatorRootFamilies

variable {E F : Structure A} {U W : X.Etale} {x : Label A U} {y : Label A W}

omit [HasInverseImage f] in
private theorem move_comparison (g : D ⟶ E) (i : W ⟶ U) (h : A.obj.map i.op x = y)
    (s : D.Sections x) :
    E.move i h ((g.comparison U x).hom.app ⊤ s) =
      (g.comparison W y).hom.app ⊤ (D.move i h s) := by
  subst y
  unfold move TestSection.eval
  simp only [eqToHom_refl, Category.comp_id]
  rw [← map_localPullbackOn, ← ConcreteCategory.comp_apply, ← Hom.comp_app, g.reindexing]
  rfl

namespace Framed

variable {r : Y ⟶ X}

/-- Transport a framed representative along a morphism of structures by applying its comparison
isomorphism to the frame without changing the chart or label. -/
def image (g : D ⟶ E) (s : D.Framed r) : E.Framed r where
  toRepresentative := s.toRepresentative
  vec := (g.comparison s.chart.1 s.label).hom.app ⊤ s.vec
  frame := isFrameOn_iso_app _ s.frame

omit [HasInverseImage f] in
private theorem image_ratio (g : D ⟶ E) {s t : D.Framed r} {z : Γ(Y, ⊤)} (h : s.Ratio t z) :
    (s.image g).Ratio (t.image g) z := by
  obtain ⟨P, i, j, l, hi, hj, v, e, hv⟩ := h
  refine ⟨P, i, j, l, hi, hj, v, ?_, hv⟩
  dsimp only [image]
  rw [move_comparison, move_comparison, e, Hom.app_smul]

omit [HasInverseImage f] in
/-- The image of a framed representative under a morphism of structures has the same weight as
the original representative. -/
theorem image_weight (g : D ⟶ E) (s : D.Framed r) : (s.image g).weight = s.weight := by
  apply congrArg s.chart.base.appTop
  apply (s.image g).frame.bijective_self.1
  change (s.image g).coord • (s.image g).vec = s.coord • (s.image g).vec
  rw [coord_spec]
  exact (congrArg value (g.section_eq s.chart.1 s.label)).symm.trans
    ((congrArg ((g.comparison s.chart.1 s.label).hom.app ⊤) s.coord_spec.symm).trans
      (Hom.app_smul _ _ _))

end Framed

namespace Basis

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Transport a basis along a morphism of
structures by applying the morphism to its framed source representative and keeping the
presentation of the label. -/
def image (g : D ⟶ E) (s : D.Basis f b p) : E.Basis f b p := ⟨s.src.image g, s.valid⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Taking the images of two bases of the same
label under a morphism of structures preserves their change of frame function. -/
theorem image_ratio (g : D ⟶ E) (s t : D.Basis f b p) :
    (s.image g).ratio (t.image g) = s.ratio t := by
  apply Scheme.eq_of_etale_local
  intro y
  obtain ⟨Z, i, hi, hy, v, hv⟩ := s.valid.comparable t.valid y
  exact ⟨Z, i, hi, hy,
    (Framed.scalar_spec ((s.image g).valid.comparable (t.image g).valid)
      i rfl (Framed.image_ratio g hv)).trans
        (Framed.scalar_spec (s.valid.comparable t.valid) i rfl hv).symm⟩

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Transporting a basis along the composite of
two structure morphisms gives its successive images under the two morphisms. -/
theorem image_comp (g : D ⟶ E) (h : E ⟶ F) (s : D.Basis f b p) :
    s.image (g ≫ h) = (s.image g).image h := rfl

end Basis

namespace BasisAt

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Transport a basis on a specified source
neighborhood along a morphism of structures, keeping that neighborhood and its label. -/
def image (g : D ⟶ E) (s : D.BasisAt f b p P) : E.BasisAt f b p P where
  label := s.label
  vec := (g.comparison P.1 s.label).hom.app ⊤ s.vec
  frame := isFrameOn_iso_app _ s.frame
  valid := s.valid

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For bases on a common source neighborhood, the
image of their product under a structure morphism has the same target vector as the product of
their images. -/
theorem image_prod (g : D ⟶ E) (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) :
    ((s.prod t).image g).target = ((s.image g).prod (t.image g)).target := by
  have h := congrArg (fun φ => Hom.app φ ⊤ (localTensor _ _ ⊤ s.vec t.vec))
    (g.multiplication P.1 s.label t.label)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, localTensor_map] at h
  have he := target_cast ((s.prod t).image g) ((s.image g).prod (t.image g)) rfl rfl h.symm
  rwa [eqToHom_refl, TestSection.map_id] at he

end BasisAt

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the frame match between inverse-image lines at
`b` pairing each basis vector with the vector of the image basis under `g`. -/
def arrowMatch (f : T ⟶ X) [HasInverseImage f] (g : D ⟶ E)
    (b : Label ((monoidPullback f).obj A) V) :
    FrameMatch (D.inverseLine f b) (E.inverseLine f b) where
  holds p x y := ∃ s : D.Basis f b p, x = s.vec ∧ y = (s.image g).vec
  frames := by
    rintro Y p _ _ ⟨s, rfl, rfl⟩
    exact ⟨s.frame, (s.image g).frame⟩
  cover p y := by
    obtain ⟨Z, i, hi, hy, s, hs⟩ := D.local_presentation f b p y
    exact ⟨Z, i, hi, hy, _, _, ⟨s, hs⟩, rfl, rfl⟩
  stable := by
    rintro Y Z p _ _ ⟨s, rfl, rfl⟩ i
    exact ⟨s.pull i rfl, s.vec_pull i rfl, (s.image g).vec_pull i rfl⟩
  agree := by
    rintro Y p _ _ _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    exact ⟨s.ratio t, s.vec_change t, by
      rw [(s.image g).vec_change (t.image g), Basis.image_ratio]⟩

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the isomorphism between the inverse-image lines
at `b` induced by matching each basis with its image under the morphism of structures `g`. -/
def arrowIso (f : T ⟶ X) [HasInverseImage f] (g : D ⟶ E)
    (b : Label ((monoidPullback f).obj A) V) : D.inverseLine f b ≅ E.inverseLine f b :=
  (arrowMatch f g b).iso (D.isLine_inverseLine f _) (E.isLine_inverseLine f _)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. On a test presenting `b`, the map of
inverse-image lines induced by a structure morphism sends each basis vector to the vector of the
image basis. -/
theorem Basis.arrow_apply (g : D ⟶ E) (s : D.Basis f b p) :
    TestSection.map p (arrowIso f g b).hom s.vec = (s.image g).vec :=
  (arrowMatch f g b).iso_apply _ _ ⟨s, rfl, rfl⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
