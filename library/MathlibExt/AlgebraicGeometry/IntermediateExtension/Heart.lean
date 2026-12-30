/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-!
# The abelian heart and restriction of t-exact functors

The cone of a morphism in the heart has degrees from −1 to 0. Truncating this cone
supplies the two objects in the admissibility criterion for an abelian subcategory.
For a monomorphism the cone belongs to the heart, and for an epimorphism it is a
shifted heart object. These bounds give preservation of monomorphisms and
epimorphisms under t-exact triangulated functors.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- For two objects in the heart of a t-structure, every map in the ambient
pretriangulated category from the first to a negative shift of the second is zero
by `TStructure.zero_of_isLE_of_isGE`. -/
lemma heartNegative {A B : t.heart.FullSubcategory} {n : ℤ}
    (f : t.heart.ι.obj A ⟶ (t.heart.ι.obj B)⟦n⟧) (hn : n < 0) : f = 0 := by
  have hB := ((t.mem_heart_iff _).mp B.property).2
  exact t.zero_of_isLE_of_isGE f 0 (-n) (by lia) ((t.mem_heart_iff _).mp A.property).1
    (t.isGE_shift B.obj 0 n (-n))

/-- The full subcategory of the heart of a t-structure on a pretriangulated
category has finite products. -/
lemma heartProducts : HasFiniteProducts t.heart.FullSubcategory := by
  have : t.heart.IsClosedUnderIsomorphisms := by unfold TStructure.heart; infer_instance
  have : t.heart.ContainsZero :=
    ⟨⟨_, isZero_zero C, (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩⟩
  have : t.heart.IsClosedUnderBinaryProducts := by
    constructor
    rintro Y ⟨p⟩
    have hl := (t.mem_heart_iff _).mp (p.prop_diag_obj (.mk .left))
    have hr := (t.mem_heart_iff _).mp (p.prop_diag_obj (.mk .right))
    have d := binaryProductTriangle_distinguished (p.diag.obj (.mk .left))
      (p.diag.obj (.mk .right))
    exact t.heart.prop_of_iso
      (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
      ((t.mem_heart_iff _).mpr ⟨t.isLE₂ _ d 0 hl.1 hr.1, t.isGE₂ _ d 0 hl.2 hr.2⟩)
  have : t.heart.IsClosedUnderFiniteProducts := .mk'
  infer_instance

variable [IsTriangulated C]

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism in the heart of a t-structure on a triangulated category
is admissible for its inclusion in the sense of `AbelianSubcategory.admissibleMorphism`. -/
lemma heartAdmissible : AbelianSubcategory.admissibleMorphism t.heart.ι = ⊤ := by
  ext A B f
  refine iff_of_true ?_ trivial
  intro Z g h d
  obtain ⟨la, ga⟩ := (t.mem_heart_iff _).mp A.property
  obtain ⟨lb, gb⟩ := (t.mem_heart_iff _).mp B.property
  have := t.isLE_shift A.obj 0 1 (-1)
  have : t.IsGE Z (-1) := t.isGE₂ _ (rot_of_distTriang _ d) (-1)
    (t.isGE_of_ge B.obj (-1) 0) (t.isGE_shift A.obj 0 1 (-1))
  have : t.IsLE Z 0 := t.isLE₂ _ (rot_of_distTriang _ d) 0 lb
    (t.isLE_of_le (A.obj⟦(1 : ℤ)⟧) (-1) 0)
  let L := (t.truncLT 0).obj Z
  have : t.IsLE L (-1) := t.isLE_truncLT_obj Z 0 (-1)
  have : t.IsGE L (-1) := by unfold L; infer_instance
  let K : t.heart.FullSubcategory := ⟨L⟦(-1 : ℤ)⟧, (t.mem_heart_iff _).mpr
    ⟨t.isLE_shift L (-1) (-1) 0, t.isGE_shift L (-1) (-1) 0⟩⟩
  let Q : t.heart.FullSubcategory := ⟨(t.truncGE 0).obj Z,
    (t.mem_heart_iff _).mpr ⟨inferInstance, inferInstance⟩⟩
  let e : K.obj⟦(1 : ℤ)⟧ ≅ L := (shiftEquiv C (1 : ℤ)).counitIso.app L
  let T := (t.triangleLTGE 0).obj Z
  refine ⟨K, Q, e.hom ≫ T.mor₁, T.mor₂, T.mor₃ ≫ e.inv⟦(1 : ℤ)⟧', ?_⟩
  apply isomorphic_distinguished T (t.triangleLTGE_distinguished 0 Z)
  refine Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ <;> simp

private lemma coneOfMono {A B : t.heart.FullSubcategory} (f : A ⟶ B) [Mono f]
    {Z : C} {g : B.obj ⟶ Z} {h : Z ⟶ A.obj⟦(1 : ℤ)⟧}
    (d : Triangle.mk (t.heart.ι.map f) g h ∈ distTriang C) : t.IsGE Z 0 := by
  have ha : AbelianSubcategory.admissibleMorphism t.heart.ι f := by rw [heartAdmissible]; trivial
  obtain ⟨K, Q, α, β, γ, d'⟩ := ha g h d
  have := AbelianSubcategory.mono_ιK (fun {_ _ _} => heartNegative t) d d'
  have hz : IsZero K := IsZero.of_mono_eq_zero (AbelianSubcategory.ιK h α) (by
    rw [← cancel_mono f, AbelianSubcategory.ιK_mor₁ d α, zero_comp])
  have : IsIso β := (Triangle.isZero₁_iff_isIso₂ _ d').mp
    ((t.heart.ι ⋙ shiftFunctor C (1 : ℤ)).map_isZero hz)
  have : t.IsGE (t.heart.ι.obj Q) 0 := ((t.mem_heart_iff _).mp Q.property).2
  exact t.isGE_of_iso (asIso β).symm 0

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (s : TStructure D)
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.TExact t s]

/-- A t-exact triangulated functor induces a functor between the full subcategories
of the two hearts. -/
@[expose] def onHeart : t.heart.FullSubcategory ⥤ s.heart.FullSubcategory :=
  s.heart.lift (t.heart.ι ⋙ F) fun A => by
    obtain ⟨ha, hb⟩ := (t.mem_heart_iff _).mp A.property
    exact (s.mem_heart_iff _).mpr ⟨F.isLE_obj t s A.obj 0, F.isGE_obj t s A.obj 0⟩

/-- A t-exact triangulated functor between pretriangulated categories is additive
on the two hearts. -/
instance onHeartAdditive : (onHeart t s F).Additive := by
  unfold onHeart
  infer_instance

/-- A t-exact triangulated functor from a triangulated category to a pretriangulated
category preserves monomorphisms on the hearts. -/
instance onHeartMono : (onHeart t s F).PreservesMonomorphisms where
  preserves {A B} f _ := by
    obtain ⟨Z, g, h, d⟩ := distinguished_cocone_triangle (t.heart.ι.map f)
    have := coneOfMono t f d
    have gz := F.isGE_obj t s Z 0
    rw [Preadditive.mono_iff_cancel_zero]
    intro W k hk
    have h₁ := ((s.mem_heart_iff _).mp W.property).1
    let R := s.heart.ι ⋙ shiftFunctor D (1 : ℤ)
    have he := R.congr_map hk
    rw [Functor.map_comp, Functor.map_zero] at he
    obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₁ _ (F.map_distinguished _ d) (R.map k) he
    have : l = 0 := s.zero_of_isLE_of_isGE l (-1) 0 (by decide)
      (s.isLE_shift W.obj 0 1 (-1)) gz
    apply R.map_injective
    rw [hl, this, zero_comp, Functor.map_zero]
    rfl

/-- A t-exact triangulated functor from a triangulated category to a pretriangulated
category preserves epimorphisms on the hearts, by
`AbelianSubcategory.exists_distinguished_triangle_of_epi`. -/
instance onHeartEpi : (onHeart t s F).PreservesEpimorphisms where
  preserves {A B} f _ := by
    obtain ⟨K, i, δ, d⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi
      (fun {_ _ _} => heartNegative t) (heartAdmissible t) f
    have := ((t.mem_heart_iff _).mp K.property).1
    have := F.isLE_obj t s K.obj 0
    rw [Preadditive.epi_iff_cancel_zero]
    intro W k hk
    have he := s.heart.ι.congr_map hk
    rw [Functor.map_comp, Functor.map_zero] at he
    obtain ⟨l, hl⟩ := Triangle.yoneda_exact₃ _ (F.map_distinguished _ d) (s.heart.ι.map k) he
    have : l = 0 := s.zero_of_isLE_of_isGE l (-1) 0 (by decide)
      (s.isLE_shift (F.obj K.obj) 0 1 (-1)) ((s.mem_heart_iff _).mp W.property).2
    apply s.heart.ι.map_injective
    rw [hl, this, comp_zero, Functor.map_zero]
    rfl

end MathlibExt.AlgebraicGeometry.IntermediateExtension
