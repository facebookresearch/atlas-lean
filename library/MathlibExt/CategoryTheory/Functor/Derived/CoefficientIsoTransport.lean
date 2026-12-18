/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.ReaderInterchange
public import Mathlib.CategoryTheory.NatIso

/-!
# Isomorphism transport of the native derived comparison

Use independent categories $C_i,D_i$, localizations $L_i$, and right derived units
$a_{ij}:L_j\circ F_{ij}\to R_{ij}\circ L_i$ as in the coefficient square.
Source coefficient isomorphisms $p_{12},p_{23}$ give native derived isomorphisms
$r_{12},r_{23},r_{13}$. They conjugate the actual comparison $\kappa$ to $\kappa'$.
No invertibility of either comparison is assumed.

A reader isomorphism $b:H\cong K$, with $H,K:D_3\to E$, gives the corresponding
conjugacy of reader arrows. Thus invertibility of those arrows is transported by
earned coefficient and reader isomorphisms.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem arrow_conjugacy {A : Type*} [Category* A]
    {X Y X' Y' : A} (s : X ≅ X') (t : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : f ≫ t.hom = s.hom ≫ g) :
    g = s.inv ≫ f ≫ t.hom := by
  calc
    _ = (s.inv ≫ s.hom) ≫ g :=
      ((congrArg (fun k => k ≫ g) s.inv_hom_id).trans (Category.id_comp _)).symm
    _ = s.inv ≫ (s.hom ≫ g) := Category.assoc _ _ _
    _ = s.inv ≫ (f ≫ t.hom) := congrArg (fun k => s.inv ≫ k) h.symm
    _ = _ := rfl

private theorem arrow_isIso_iff {A : Type*} [Category* A]
    {X Y X' Y' : A} (s : X ≅ X') (t : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : f ≫ t.hom = s.hom ≫ g) :
    IsIso f ↔ IsIso g := by
  constructor
  · intro hf
    letI := hf
    rw [arrow_conjugacy s t f g h]
    infer_instance
  · intro hg
    letI := hg
    have h' : g ≫ t.inv = s.inv ≫ f := by
      calc
        _ = (s.inv ≫ f ≫ t.hom) ≫ t.inv :=
          congrArg (fun k => k ≫ t.inv) (arrow_conjugacy s t f g h)
        _ = s.inv ≫ f := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [arrow_conjugacy s.symm t.symm g f h']
    infer_instance

private theorem arrow_reader_isIso_iff {A B : Type*} [Category* A] [Category* B]
    {X Y X' Y' : A} (s : X ≅ X') (t : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : f ≫ t.hom = s.hom ≫ g)
    (H K : A ⥤ B) (b : H ≅ K) : IsIso (H.map f) ↔ IsIso (K.map g) := by
  let s' := H.mapIso s ≪≫ b.app X'
  let t' := H.mapIso t ≪≫ b.app Y'
  have h' : H.map f ≫ t'.hom = s'.hom ≫ K.map g := by
    change H.map f ≫ (H.map t.hom ≫ b.hom.app Y') =
      (H.map s.hom ≫ b.hom.app X') ≫ K.map g
    calc
      _ = H.map (f ≫ t.hom) ≫ b.hom.app Y' := (H.map_comp_assoc _ _ _).symm
      _ = H.map (s.hom ≫ g) ≫ b.hom.app Y' :=
        congrArg (fun k => H.map k ≫ b.hom.app Y') h
      _ = H.map s.hom ≫ H.map g ≫ b.hom.app Y' := H.map_comp_assoc _ _ _
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun k => H.map s.hom ≫ k) (b.hom.naturality g)
  exact arrow_isIso_iff s' t' _ _ h'

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uE vE

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {E : Type uE} [Category.{vE} E]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃} {F₁₃ F₁₃' : C₁ ⥤ C₃}
  {RF₁₂ RF₁₂' : D₁ ⥤ D₂} {RF₂₃ RF₂₃' : D₂ ⥤ D₃}
  {RF₁₃ RF₁₃' : D₁ ⥤ D₃}
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')
  (a₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (a₁₂' : F₁₂' ⋙ L₂ ⟶ L₁ ⋙ RF₁₂')
  (a₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (a₂₃' : F₂₃' ⋙ L₃ ⟶ L₂ ⋙ RF₂₃')
  (a₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) (a₁₃' : F₁₃' ⋙ L₃ ⟶ L₁ ⋙ RF₁₃')
  [RF₁₂.IsRightDerivedFunctor a₁₂ W₁] [RF₁₂'.IsRightDerivedFunctor a₁₂' W₁]
  [RF₂₃.IsRightDerivedFunctor a₂₃ W₂] [RF₂₃'.IsRightDerivedFunctor a₂₃' W₂]
  [RF₁₃.IsRightDerivedFunctor a₁₃ W₁] [RF₁₃'.IsRightDerivedFunctor a₁₃' W₁]
  (p₁₂ : F₁₂ ≅ F₁₂') (p₂₃ : F₂₃ ≅ F₂₃')

/-- **Earned coefficient-isomorphism square.** Let $p_{12},p_{23}$ be source coefficient
isomorphisms. Their horizontal composite, transported by $e,e'$, is $p_{13}$.
The native derived isomorphisms satisfy
$$
(r_{12}*r_{23})\circ\kappa=\kappa'\circ r_{13}.
$$
Here all $r_{ij}$ come from native right derived isomorphism transport of $L_j(p_{ij})$.

Source: derived here. -/
theorem nativeCompositionCoefficient_isoSquare :
    natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃ ≫
        (NatIso.hcomp
          (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁
            (Functor.isoWhiskerRight p₁₂ L₂))
          (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂
            (Functor.isoWhiskerRight p₂₃ L₃))).hom =
      (rightDerivedNatIso RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
        (Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃)).hom ≫
          natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃' := by
  simpa only [rightDerivedNatIso_hom, NatIso.hcomp_hom, Iso.trans_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom] using
      nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
        a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂.hom p₂₃.hom

/-- **Component invertibility is transported.** For $X\in D_1$, the component
$\kappa_X$ is invertible exactly when $\kappa'_X$ is invertible. The source and target
coefficient isomorphisms are the earned native isomorphisms above.

Source: derived here. -/
theorem nativeCompositionCoefficient_isIso_iff (X : D₁) :
    IsIso ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
      a₁₂ a₂₃ a₁₃).app X) ↔
      IsIso ((natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
        a₁₂' a₂₃' a₁₃').app X) := by
  let s := rightDerivedNatIso RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
    (Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃)
  let t := NatIso.hcomp
    (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (Functor.isoWhiskerRight p₁₂ L₂))
    (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (Functor.isoWhiskerRight p₂₃ L₃))
  have h := congrArg (fun k => k.app X)
    (nativeCompositionCoefficient_isoSquare L₁ L₂ L₃ W₁ W₂ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' p₁₂ p₂₃)
  exact arrow_isIso_iff (s.app X) (t.app X) _ _ h

/-- **Reader-isomorphism transport.** Let $H,K:D_3\to E$ and $b:H\cong K$.
For the native comparison components and coefficient isomorphisms,
$$
H(\kappa_X)\text{ is invertible}
 \quad\Longleftrightarrow\quad K(\kappa'_X)\text{ is invertible}.
$$
Every endpoint isomorphism is built from $b$ and the native derived coefficient isomorphisms;
no faithfulness or exactness of the readers is assumed.

Source: derived here. -/
theorem nativeCompositionReader_isIso_iff (H K : D₃ ⥤ E) (b : H ≅ K) (X : D₁) :
    IsIso (H.map ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
      a₁₂ a₂₃ a₁₃).app X)) ↔
      IsIso (K.map ((natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
        a₁₂' a₂₃' a₁₃').app X)) := by
  let s := rightDerivedNatIso RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
    (Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃)
  let t := NatIso.hcomp
    (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (Functor.isoWhiskerRight p₁₂ L₂))
    (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (Functor.isoWhiskerRight p₂₃ L₃))
  have h₀ := congrArg (fun k => k.app X)
    (nativeCompositionCoefficient_isoSquare L₁ L₂ L₃ W₁ W₂ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' p₁₂ p₂₃)
  exact arrow_reader_isIso_iff (s.app X) (t.app X) _ _ h₀ H K b

/-- **The original-unit reader has the earned coefficient-isomorphism square.**
Put $p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$, let $r_{12},r_{23}$ be the native
derived coefficient isomorphisms, and let $\sigma=\kappa L_1\circ a_{13}$ and
$\sigma'=\kappa'L_1\circ a'_{13}$ be the original-unit transformations. Then
$$
(r_{12}*r_{23})L_1\circ\sigma=\sigma'\circ L_3(p_{13}).
$$
Both endpoint isomorphisms come from actual coefficient isomorphisms. The original
units remain arbitrary right derived units; they are not assumed invertible.

Source: derived here. -/
theorem nativeCompositionSourceCoefficient_isoSquare :
    a₁₃ ≫ whiskerLeft L₁
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃) ≫
        (Functor.isoWhiskerLeft L₁ (NatIso.hcomp
          (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁
            (Functor.isoWhiskerRight p₁₂ L₂))
          (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂
            (Functor.isoWhiskerRight p₂₃ L₃)))).hom =
      (Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃).hom ≫
        a₁₃' ≫ whiskerLeft L₁
          (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃') := by
  ext X
  simpa only [NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    rightDerivedNatIso_hom, NatIso.hcomp_hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc] using
      nativeCompositionCoefficient_sourceReader L₁ L₂ L₃ W₁ e e'
        a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂.hom p₂₃.hom X

/-- **Original-unit reader invertibility is transported by actual coefficients.**
For $X\in C_1$, the actual original-unit arrow $\sigma_X$ is invertible exactly
when $\sigma'_X$ is invertible. The source endpoint map is $L_3((p_{13})_X)$
and the target endpoint map is $(r_{12}*r_{23})_{L_1X}$.
The original unit itself is not required to be an isomorphism.

Source: derived here. -/
theorem nativeCompositionSourceCoefficient_isIso_iff (X : C₁) :
    IsIso (a₁₃.app X ≫
      (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app (L₁.obj X)) ↔
      IsIso (a₁₃'.app X ≫
        (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
          a₁₂' a₂₃' a₁₃').app (L₁.obj X)) := by
  let s := Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃
  let t := Functor.isoWhiskerLeft L₁ (NatIso.hcomp
    (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (Functor.isoWhiskerRight p₁₂ L₂))
    (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (Functor.isoWhiskerRight p₂₃ L₃)))
  have h := NatTrans.congr_app
    (nativeCompositionSourceCoefficient_isoSquare L₁ L₂ L₃ W₁ W₂ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' p₁₂ p₂₃) X
  refine arrow_isIso_iff (s.app X) (t.app X) _ _ ?_
  simpa only [Category.assoc] using h

/-- **Original-unit reader changes and coefficient isomorphisms preserve invertibility.**
For arbitrary $H,K:D_3\to E$, an actual reader isomorphism $b:H\cong K$, and
$X\in C_1$, one has
$$
H(\sigma_X)\text{ is invertible}
 \quad\Longleftrightarrow\quad K(\sigma'_X)\text{ is invertible}.
$$
The source and target conjugating maps use the actual original-unit coefficient
square and $b$. Reader faithfulness and exactness are not assumptions.

Source: derived here. -/
theorem nativeCompositionSourceReader_isIso_iff (H K : D₃ ⥤ E) (b : H ≅ K) (X : C₁) :
    IsIso (H.map (a₁₃.app X ≫
      (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app (L₁.obj X))) ↔
      IsIso (K.map (a₁₃'.app X ≫
        (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
          a₁₂' a₂₃' a₁₃').app (L₁.obj X))) := by
  let s := Functor.isoWhiskerRight (e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e') L₃
  let t := Functor.isoWhiskerLeft L₁ (NatIso.hcomp
    (rightDerivedNatIso RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (Functor.isoWhiskerRight p₁₂ L₂))
    (rightDerivedNatIso RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (Functor.isoWhiskerRight p₂₃ L₃)))
  have h := NatTrans.congr_app
    (nativeCompositionSourceCoefficient_isoSquare L₁ L₂ L₃ W₁ W₂ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' p₁₂ p₂₃) X
  refine arrow_reader_isIso_iff (s.app X) (t.app X) _ _ ?_ H K b
  simpa only [Category.assoc] using h

end CategoryTheory.Functor
