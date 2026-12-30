/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.ProductOpenPatch
public import MathlibExt.AlgebraicGeometry.RootStackArtin.ComparisonPatch
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Local tests for the atlas projection

Suppose the paired open charts jointly cover `U ×_X T`, their second charts cover `T`, and each
local comparison scheme is smooth and surjective over its second chart. Then the global comparison
scheme is smooth and surjective over `T`.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace AtlasLocality
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry GeneralStackGeometry Opposite
universe u
variable {X : Scheme.{u}} {U T : Over X} (Q : Over (U ⨯ T))
/-- The diagonal model regarded as a scheme over the second parameter. -/
abbrev tested : Over T := (Over.map prod.snd).obj Q

variable {I : Type u} {A W : I → Over X} (i : ∀ k, A k ⟶ U) (j : ∀ k, W k ⟶ T)
/-- The product of the two chart maps in the slice. -/
abbrev h (k) := prod.map (i k) (j k)
/-- The base change of the diagonal model to a pair of charts. -/
abbrev E (k) := (Over.pullback (h i j k)).obj Q
/-- The pulled-back diagonal model projected to the second chart. -/
abbrev testedPatch (k) := (Over.map prod.snd).obj (E Q i j k)
/-- The map back to the original diagonal model. -/
abbrev m (k) := (pullback.fst Q.hom (h i j k)).left

private lemma triangle (k) : m Q i j k ≫ (tested Q).hom.left = (testedPatch Q i j k).hom.left ≫
    (j k).left := by
  apply (Over.forget X).congr_map (f := pullback.fst Q.hom (h i j k) ≫ Q.hom ≫ prod.snd)
    (g := (pullback.snd Q.hom (h i j k) ≫ prod.snd) ≫ j k)
  rw [← Category.assoc, pullback.condition, Category.assoc, prod.map_snd, Category.assoc]

/-- Smoothness on the source and surjectivity on the target follow from the local representing
schemes of the two-point fibres, with joint coverage tested on actual scheme points. -/
theorem glue (ho : ∀ k, IsOpenImmersion (i k).left) (hj : ∀ k, IsOpenImmersion (j k).left)
    (hc : ∀ z : (U ⨯ T).left, ∃ k a t, (i k).left a = (prod.fst (X := U) (Y := T)).left z ∧
      (j k).left t = (prod.snd (X := U) (Y := T)).left z)
    (cov : ∀ t : T.left, ∃ k z, (j k).left z = t)
    (localProp : ∀ k, Smooth (testedPatch Q i j k).hom.left ∧ Surjective
      (testedPatch Q i j k).hom.left) :
    Smooth (tested Q).hom.left ∧ Surjective (tested Q).hom.left := by
  have squares k := (IsPullback.of_hasPullback Q.hom (h i j k)).map (Over.forget X)
  have hm (k) : IsOpenImmersion (m Q i j k) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion)
    (squares k).flip (ProductOpenPatch.isOpen (i k) (j k))
  have covers (q : Q.left.left) : ∃ k p, m Q i j k p = q := by
    obtain ⟨k, a, t, ha, ht⟩ := hc (Q.hom.left q)
    obtain ⟨v, hv⟩ := ProductOpenPatch.preimage (i k) (j k) _ a t ha ht
    obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback (squares k) q v hv.symm
    exact ⟨k, p, hp⟩
  let C : Q.left.left.OpenCover := Scheme.Cover.mkOfCovers I (fun k ↦ (E Q i j k).left.left)
    (m Q i j) covers hm
  have srcLocal : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  constructor
  · apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) C
    intro k
    change Smooth (m Q i j k ≫ (tested Q).hom.left)
    change I at k
    erw [triangle Q i j k]
    exact MorphismProperty.comp_mem (@Smooth) _ _ (localProp k).1 (inferInstanceAs (Smooth
      (j k).left))
  · constructor
    intro t
    obtain ⟨k, z, hz⟩ := cov t
    obtain ⟨p, hp⟩ := (localProp k).2.surj z
    exact ⟨m Q i j k p, (congrArg (fun f : (E Q i j k).left.left ⟶ T.left ↦ f p)
      (triangle Q i j k)).trans ((congrArg (j k).left hp).trans hz)⟩

/-- Smoothness and surjectivity of a projection can be checked on any scheme isomorphic
in the iterated slice. -/
lemma transfer {V : Over X} {A B : Over V} (e : A ≅ B) (hs : Smooth B.hom.left)
    (hp : Surjective B.hom.left) :
    Smooth A.hom.left ∧ Surjective A.hom.left := by
  let l := ((Over.forget V ⋙ Over.forget X).mapIso e).hom
  have h : l ≫ B.hom.left = A.hom.left := congrArg Over.Hom.left (Over.w e.hom)
  rw [← h]
  exact ⟨MorphismProperty.comp_mem (@Smooth) _ _ (inferInstanceAs (Smooth l)) hs,
    ⟨hp.surj.comp l.surjective⟩⟩

end AtlasLocality
end AlgebraicGeometry.RootStackArtin
