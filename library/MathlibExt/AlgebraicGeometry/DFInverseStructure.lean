/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFInverseChart

/-!
# The inverse-image structure

The reindexing map respects the unit because it preserves the distinguished section.
For multiplication, use the same two framed source labels before and after reindexing.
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

omit [HasInverseImage f] in
/-- If trivializations send two section morphisms to the identity and `φ` carries the pullback
of the first section to the second, composing `φ` with the second trivialization gives the
pullback of the first via the structure module comparison. -/
theorem unit_of_section {L : X.Modules} {M : T.Modules} (g : T ⟶ X)
    (s : Section L) (t : Section M) (u : L ≅ structureModule X) (v : M ≅ structureModule T)
    (hs : s ≫ u.hom = 𝟙 _) (ht : t ≫ v.hom = 𝟙 _) (φ : (pullback g).obj L ⟶ M)
    (e : pullbackSection g s ≫ φ = t) :
    φ ≫ v.hom = (pullback g).map u.hom ≫ (pullbackStructureModuleIso g).hom := by
  have : IsIso s := IsIso.of_isIso_fac_right hs
  have : IsIso (pullbackSection g s) := by unfold pullbackSection; infer_instance
  apply (cancel_epi (pullbackSection g s)).mp
  rw [← Category.assoc, e, ht]
  change _ = ((pullbackStructureModuleIso g).inv ≫ (pullback g).map s) ≫ _
  rw [Category.assoc, ← Category.assoc ((pullback g).map s), ← Functor.map_comp, hs,
    (pullback g).map_id, Category.id_comp, Iso.inv_hom_id]

variable (D f)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Transport of inverse-image lines along
equality of labels sends the distinguished section at the first label to that at the second. -/
theorem section_cast (e : a = b) :
    D.inverseSection f a ≫ eqToHom (congrArg (D.inverseLine f (V := V)) e) =
    D.inverseSection f b := by subst b; simp

variable {W : T.Etale}

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Reindexing the line at the unit along a chart
arrow and then applying the unit isomorphism agrees with the pullback of the unit isomorphism,
via preservation of one and the structure module comparison. -/
theorem inverse_reindex_unit (i : W ⟶ V) :
    (D.inverseReindex f i 1).hom ≫ eqToHom
      (congrArg (D.inverseLine f (V := W))
        (map_one (((monoidPullback f).obj A).obj.map i.op).hom)) ≫ (D.inverseUnit f W).hom =
    (pullback i.left).map (D.inverseUnit f V).hom ≫
      (pullbackStructureModuleIso i.left).hom := by
  rw [← Category.assoc (D.inverseReindex f i 1).hom]
  apply unit_of_section _ _ _ _ _ (D.inverse_unit_section f V) (D.inverse_unit_section f W)
  rw [← Category.assoc, D.inverse_reindex_section,
    D.section_cast f (map_one (((monoidPullback f).obj A).obj.map i.op).hom)]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Reindexing the multiplication of inverse-image
lines along a chart arrow agrees with tensoring the two reindexings and then multiplying, via
the native pullback tensor comparison and preservation of label products. -/
theorem inverse_reindex_mult (i : W ⟶ V) (a b : Label ((monoidPullback f).obj A) V) :
    let m := ((monoidPullback f).obj A).obj.map i.op
    (pullback i.left).map (D.inverseMultiplication f a b).hom ≫
        (D.inverseReindex f i (a * b)).hom =
      ((nativePullbackTensor i.left).comparison (D.inverseLine f a) (D.inverseLine f b)).hom ≫
        tensorMap (D.inverseReindex f i a).hom (D.inverseReindex f i b).hom ≫
        (D.inverseMultiplication f (m a) (m b)).hom ≫
        eqToHom (congrArg (D.inverseLine f (V := W)) (map_mul m.hom a b).symm) := by
  intro m
  let e := map_mul m.hom a b
  apply (cancel_mono (eqToHom (congrArg (D.inverseLine f (V := W)) e))).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  apply FrameEquations.hom_ext (D.isLine_inverseLine f _)
  intro Y p y
  obtain ⟨Z, j, hj, hy, h⟩ := D.local_two f (m a) (m b) p y
  obtain ⟨P, ⟨s⟩, ⟨t⟩⟩ := h _ rfl
  let q := j ≫ p
  let u := s.basis.up i (b := a) rfl rfl
  let v := t.basis.up i (b := b) rfl rfl
  let S : D.BasisAt f a (q ≫ i.left) u.src.chart := ⟨s.label, s.vec, s.frame, u.valid⟩
  let T : D.BasisAt f b (q ≫ i.left) u.src.chart := ⟨t.label, t.vec, t.frame, v.valid⟩
  refine ⟨Z, j, hj, hy, _, factor_frame q (rfl : q ≫ i.left = _)
    (frame_pair S.target_frame T.target_frame), ?_⟩
  rw [TestSection.map_comp, map_factor, S.mult_apply,
    TestSection.map_comp _ ((nativePullbackTensor _).comparison _ _).hom,
    factor_pair, TestSection.map_comp _ (tensorMap _ _), map_pair]
  have hs := s.basis.map_reindex i a rfl
  have ht := t.basis.map_reindex i b rfl
  change TestSection.map q _ (factor i.left q rfl S.target) = s.target at hs
  change TestSection.map q _ (factor i.left q rfl T.target) = t.target at ht
  rw [hs, ht, s.mult_apply]
  exact (s.prod t).basis.reindex_apply i (b := a * b) e rfl

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. Deligne–Faltings structure on the actual étale
inverse-image monoid. -/
def inverseStructure : Structure ((monoidPullback f).obj A) where
  chart := D.inverseChart f
  tensorPullback i := nativePullbackTensor i.left
  reindex i := D.inverseReindex f i
  reindex_section i := D.inverse_reindex_section f i
  reindex_unit i := D.inverse_reindex_unit f i
  reindex_multiplication i := D.inverse_reindex_mult f i
  identity := D.inverse_identity f
  composition i j := D.inverse_composition f i j

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
