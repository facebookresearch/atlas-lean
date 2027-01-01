/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Heart

/-!
# A common source of maps in the heart

For a t-exact triangulated functor with a fully faithful left adjoint, apply the
left adjoint to a restricted heart object and truncate in degrees at least zero.
This gives a heart object from which two maps can realize a prescribed comparison
after restriction.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure C) (s : TStructure D) (F : C ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated] [F.TExact t s]

omit [IsTriangulated C] in
private lemma mapTruncation (H : C) [s.IsGE (F.obj H) 0] :
    IsIso (F.map ((t.truncGEπ 0).app H)) := by
  have := F.isGE_obj t s ((t.truncGE 0).obj H) 0
  have : t.IsLE ((t.truncLT 0).obj H) (-1) := t.isLE_truncLT_obj H 0 (-1)
  have : IsIso ((s.truncGE 0).map (F.map ((t.truncGEπ 0).app H))) :=
    s.isIso₂_truncGE_map_of_isLE _ (F.map_distinguished _ (t.triangleLTGE_distinguished 0 H))
      (-1) 0 (by decide) (F.isLE_obj t s ((t.truncLT 0).obj H) (-1))
  let u : F.obj H ⟶ F.obj ((t.truncGE 0).obj H) := F.map ((t.truncGEπ 0).app H)
  exact IsIso.of_isIso_fac_right ((s.truncGEπ 0).naturality u)

variable {L : D ⥤ C}

omit [IsTriangulated C] [IsTriangulated D] in
private lemma leftBound (a : L ⊣ F) (X : D) (hx : s.IsLE X 0) :
    t.IsLE (L.obj X) 0 := by
  rw [t.isLE_iff_orthogonal 0 1 rfl]
  intro Y f _
  apply (a.homEquiv X Y).injective
  rw [s.zero_of_isLE_of_isGE (a.homEquiv X Y f) 0 1 (by decide) hx (F.isGE_obj t s Y 1),
    Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

/-- Suppose a triangulated functor between triangulated categories is t-exact and
has a left adjoint with invertible unit. For any morphism between the images of two
heart objects, there is a span in the source heart whose first leg becomes invertible
and whose second leg becomes the first followed by the prescribed morphism. -/
theorem commonSource (a : L ⊣ F) [IsIso a.unit] (A B : t.heart.FullSubcategory)
    (b : (onHeart t s F).obj A ⟶ (onHeart t s F).obj B) :
    ∃ (P : t.heart.FullSubcategory) (p : P ⟶ A) (q : P ⟶ B),
      IsIso ((onHeart t s F).map p) ∧ (onHeart t s F).map p ≫ b = (onHeart t s F).map q := by
  obtain ⟨ha, ga⟩ := (t.mem_heart_iff _).mp A.property
  let X := F.obj A.obj
  let H := L.obj X
  have : t.IsLE H 0 := leftBound t s F a X (F.isLE_obj t s A.obj 0)
  have gx : s.IsGE ((𝟭 D).obj X) 0 := F.isGE_obj t s A.obj 0
  have : s.IsGE (F.obj H) 0 := s.isGE_of_iso ((asIso a.unit).app X) 0
  let P : t.heart.FullSubcategory := ⟨(t.truncGE 0).obj H,
    (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩
  let u : X ⟶ F.obj P.obj := a.unit.app X ≫ F.map ((t.truncGEπ 0).app H)
  have := mapTruncation t s F H
  have : IsIso u := by unfold u; infer_instance
  have leg (Y : t.heart.FullSubcategory) (c : X ⟶ F.obj Y.obj) :
      ∃ f : P ⟶ Y, u ≫ F.map f.hom = c := by
    have := ((t.mem_heart_iff _).mp Y.property).2
    let v := (a.homEquiv X Y.obj).symm c
    refine ⟨ObjectProperty.homMk (t.descTruncGE v 0), ?_⟩
    change (a.unit.app X ≫ F.map ((t.truncGEπ 0).app H)) ≫ F.map (t.descTruncGE v 0) = c
    rw [Category.assoc, ← F.map_comp, t.π_descTruncGE]
    exact (a.homEquiv X Y.obj).apply_symm_apply c
  obtain ⟨p, hp⟩ := leg A (𝟙 X)
  let b' : F.obj A.obj ⟶ F.obj B.obj := b.hom
  obtain ⟨q, hq⟩ := leg B b'
  refine ⟨P, p, q, ?_, ?_⟩
  · rw [← isIso_iff_of_reflects_iso _ s.heart.ι]
    change IsIso (F.map p.hom)
    exact IsIso.of_isIso_fac_left hp
  · apply s.heart.ι.map_injective
    change F.map p.hom ≫ b' = F.map q.hom
    rw [← cancel_epi u, ← Category.assoc, hp, hq, Category.id_comp]

end MathlibExt.AlgebraicGeometry.IntermediateExtension
