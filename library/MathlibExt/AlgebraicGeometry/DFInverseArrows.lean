/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFBasisMorphisms

/-!
# The inverse image on structure morphisms

The descended isomorphisms preserve sections, units, products and reindexing. The
identity and composition laws can be tested on a single framed presentation.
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

variable (f)

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the map of inverse-image lines induced by a
structure morphism sends the distinguished section at each label to the corresponding
distinguished section. -/
theorem arrow_section (g : D ⟶ E) (b : Label ((monoidPullback f).obj A) V) :
    D.inverseSection f b ≫ (arrowIso f g b).hom = E.inverseSection f b := by
  apply value_injective
  rw [value_comp]
  apply TestSection.ext (E.isLine_inverseLine f _)
  intro Y p _ y
  obtain ⟨Z, i, hi, hy, x, hx⟩ := D.local_presentation f b p y
  let s : D.Basis f b (i ≫ p) := ⟨x, hx⟩
  refine ⟨Z, i, hi, hy, ?_⟩
  rw [← map_eval, s.eval_section, (s.image g).eval_section, TestSection.map_smul,
    s.arrow_apply]
  exact congrArg (fun r : Γ(Z, ⊤) => r • (s.image g).vec) (s.src.image_weight g).symm

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. At the unit label, the map of inverse-image
lines induced by a structure morphism followed by the target unit isomorphism equals the source
unit isomorphism. -/
theorem arrow_unit (g : D ⟶ E) (V : T.Etale) :
    (arrowIso f g (V := V) 1).hom ≫ (E.inverseUnit f V).hom = (D.inverseUnit f V).hom := by
  have := D.isIso_inverseSection_one f V
  apply (cancel_epi (D.inverseSection f (V := V) 1)).mp
  rw [← Category.assoc, arrow_section, inverse_unit_section, inverse_unit_section]

variable {f}

private theorem BasisAt.arrow_target (g : D ⟶ E) (s : D.BasisAt f b p P) :
    TestSection.map p (arrowIso f g b).hom s.target = (s.image g).target :=
  s.basis.arrow_apply g

variable (f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For two labels on one chart, applying a
structure morphism to both inverse-image lines and then multiplying agrees with multiplying and
then applying the morphism at the product label. -/
theorem arrow_multiplication (g : D ⟶ E) (a b : Label ((monoidPullback f).obj A) V) :
    tensorMap (arrowIso f g a).hom (arrowIso f g b).hom ≫
      (E.inverseMultiplication f a b).hom =
    (D.inverseMultiplication f a b).hom ≫ (arrowIso f g (a * b)).hom := by
  refine (D.productMatch f a b).hom_ext ?_ (E.isLine_inverseLine f _)
  rintro Y p _ _ ⟨P, s, t, rfl, rfl⟩
  rw [TestSection.map_comp, TestSection.map_comp, map_pair, BasisAt.arrow_target,
    BasisAt.arrow_target, BasisAt.mult_apply, BasisAt.mult_apply, BasisAt.arrow_target,
    BasisAt.image_prod]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Along a chart arrow, the pullback of the map
induced by a structure morphism followed by reindexing equals reindexing followed by the induced
map at the restricted label. -/
theorem arrow_reindexing (g : D ⟶ E) {W : T.Etale} (i : W ⟶ V)
    (b : Label ((monoidPullback f).obj A) V) :
    (pullback i.left).map (arrowIso f g b).hom ≫ (E.inverseReindex f i b).hom =
      (D.inverseReindex f i b).hom ≫
        (arrowIso f g (((monoidPullback f).obj A).obj.map i.op b)).hom := by
  refine (D.reindexMatch f i (b := b) rfl).hom_ext ?_ (E.isLine_inverseLine f _)
  rintro Y p _ _ ⟨s, rfl, rfl⟩
  rw [TestSection.map_comp, TestSection.map_comp, map_factor, Basis.arrow_apply,
    s.map_reindex i b rfl, s.arrow_apply]
  exact (s.image g).map_reindex i b rfl

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the morphism between inverse-image structures
induced by `g : D ⟶ E` over the fixed monoid sheaf. -/
def inverseArrow (g : D ⟶ E) : (D.inverseData f).pulled ⟶ (E.inverseData f).pulled where
  comparison _ := arrowIso f g
  section_eq _ := arrow_section f g
  unit := arrow_unit f g
  multiplication _ := arrow_multiplication f g
  reindexing i := arrow_reindexing f g i

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the inverse image of the identity structure
morphism is the identity of the inverse-image structure. -/
theorem inverseArrow_id (D : Structure A) :
    inverseArrow f (𝟙 D) = 𝟙 (D.inverseData f).pulled := by
  apply StructureHom.ext
  intro V b
  apply Iso.ext
  change (arrowIso f (𝟙 D) b).hom = 𝟙 (D.inverseLine f b)
  refine (arrowMatch f (𝟙 D) b).hom_ext ?_ (D.isLine_inverseLine f _)
  rintro Y p _ _ ⟨s, rfl, rfl⟩
  rw [s.arrow_apply, TestSection.map_id]
  rfl

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the inverse image of a composite of two
structure morphisms is the composite of their inverse images. -/
theorem inverseArrow_comp (g : D ⟶ E) (h : E ⟶ F) :
    inverseArrow f (g ≫ h) = inverseArrow f g ≫ inverseArrow f h := by
  apply StructureHom.ext
  intro V b
  apply Iso.ext
  change (arrowIso f (g ≫ h) b).hom = (arrowIso f g b).hom ≫ (arrowIso f h b).hom
  refine (arrowMatch f (g ≫ h) b).hom_ext ?_ (F.isLine_inverseLine f _)
  rintro Y p _ _ ⟨s, rfl, rfl⟩
  rw [TestSection.map_comp, Basis.arrow_apply, Basis.arrow_apply, Basis.arrow_apply,
    Basis.image_comp]

omit [HasInverseImage f] in
private theorem read_comparison (g : D ⟶ E) (i : W ⟶ U) (h : A.obj.map i.op x = y)
    {p : Y ⟶ U.left} {q : Y ⟶ W.left} (e : q ≫ i.left = p)
    (s : TestSection ((D.chart U).module x) p) :
    E.readSection i h q e (TestSection.map p (g.comparison U x).hom s) =
      TestSection.map q (g.comparison W y).hom (D.readSection i h q e s) := by
  subst y
  unfold readSection
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id, ← map_factor,
    ← TestSection.map_comp, g.reindexing, TestSection.map_comp]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a structure morphism `g : D ⟶ E` at a
label `x`, pulling back its comparison and then applying the generator comparison for `E` agrees
with the generator comparison for `D` followed by the induced morphism at the generator of `x`. -/
theorem arrow_normalization (g : D ⟶ E) (U : X.Etale) (x : Label A U) :
    (pullback (projection f U)).map (g.comparison U x).hom ≫
      (E.generatorIso f U x).hom =
    (D.generatorIso f U x).hom ≫ (arrowIso f g (generator f A U x)).hom := by
  refine (D.generatorMatch f U x).hom_ext ?_ (E.isLine_inverseLine f _)
  rintro Y p _ _ ⟨P, i, s, h, v, hv, he, rfl, rfl⟩
  rw [TestSection.map_comp, TestSection.map_comp, map_factor, generator_apply i s h hv he,
    BasisAt.arrow_target]
  refine generator_apply i (s.image g) h (map_frame _ _ hv) ?_
  refine (read_comparison (U := U) g i.1 h (Neighborhood.fac i) v).trans ?_
  exact (congrArg (TestSection.map P.base (g.comparison P.1 s.label).hom) he).trans
    (map_eval _ _ _ _)

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
