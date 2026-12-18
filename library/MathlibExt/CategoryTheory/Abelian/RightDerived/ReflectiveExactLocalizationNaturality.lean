/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalization

/-!
# Naturality of derived reflective localization

For the unit $η_H:H\to RLH$, put $u_H^n=L\mathrm R^nη_H$.
For $α:F\to G$, put $a_n=L\mathrm R^nα$, $b_n=L\mathrm R^n(RLα)$.
Then $b_n\circ u_F^n=u_G^n\circ a_n$, giving conjugation and
equivalent invertibility conditions.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$ and $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality, right derivation, and exactness of the reflector.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  (F G : C ⥤ E) [F.Additive] [G.Additive]

/-- **Pointwise unit square.** For $α:F\to G$, $n\ge0$, $X\in C$, set
$u_H=L\mathrm R^nη_H$, $a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$,
where $η_H:H\to RLH$ is the unit. Then $b_X\circ(u_F)_X=(u_G)_X\circ a_X$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality and preservation of composition. -/
theorem rightDerived_localization_unit_naturality_app
    (α : F ⟶ G) (n : ℕ) (X : C) :
    L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X) ≫
        L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) =
      L.map ((NatTrans.rightDerived α n).app X) ≫
        L.map ((NatTrans.rightDerived (whiskerLeft G adj.unit) n).app X) := by
  have hunit :
      whiskerLeft F adj.unit ≫ whiskerRight α (L ⋙ R) =
        α ≫ whiskerLeft G adj.unit := by
    apply NatTrans.ext'
    funext Y
    change adj.unit.app (F.obj Y) ≫ (L ⋙ R).map (α.app Y) =
      α.app Y ≫ adj.unit.app (G.obj Y)
    exact (adj.unit.naturality (α.app Y)).symm
  have hd := congrArg
    (fun β : F ⟶ G ⋙ (L ⋙ R) => (NatTrans.rightDerived β n).app X) hunit
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp] using
    congrArg (fun f => L.map f) hd

/-- **Localized derived unit.** The unit $η_F:F\to RLF$ induces
$u_F^n:L\mathrm R^nF\cong L\mathrm R^n(RLF)$ for $n\ge0$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Invertibility of $Lη$ and exactness of $L$. -/
def rightDerivedLocalizationUnitIso (n : ℕ) :
    F.rightDerived n ⋙ L ≅ (F ⋙ (L ⋙ R)).rightDerived n ⋙ L := by
  letI := adj.rightDerived_localization_unit_isIso F n
  exact asIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L)

/-- **Unit component.** For $n\ge0$, $X\in C$, the canonical unit
$u_F^n:L\mathrm R^nF\cong L\mathrm R^n(RLF)$ has component
$(u_F^n)_X=L((\mathrm R^nη_F)_X)$, with $η_F:F\to RLF$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The defining coefficient unit and postcomposition. -/
@[simp]
theorem rightDerivedLocalizationUnitIso_hom_app (n : ℕ) (X : C) :
    (adj.rightDerivedLocalizationUnitIso F n).hom.app X =
      L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X) := rfl

/-- **Unit-isomorphism naturality.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$. The canonical units
$u_H:L\mathrm R^nH\cong L\mathrm R^n(RLH)$ satisfy $b\circ u_F=u_G\circ a$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** The derived adjunction-unit square. -/
theorem rightDerivedLocalizationUnitIso_naturality (α : F ⟶ G) (n : ℕ) :
    (adj.rightDerivedLocalizationUnitIso F n).hom ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L =
      whiskerRight (NatTrans.rightDerived α n) L ≫
        (adj.rightDerivedLocalizationUnitIso G n).hom := by
  apply NatTrans.ext'
  funext X
  change L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X) ≫
      L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) =
    L.map ((NatTrans.rightDerived α n).app X) ≫
      L.map ((NatTrans.rightDerived (whiskerLeft G adj.unit) n).app X)
  exact adj.rightDerived_localization_unit_naturality_app F G α n X

/-- **Original-map conjugation.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$ and
$u_H:L\mathrm R^nH\cong L\mathrm R^n(RLH)$. Then $a=u_G^{-1}\circ b\circ u_F$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality and the inverse target unit. -/
theorem rightDerived_localization_coefficient_eq (α : F ⟶ G) (n : ℕ) :
    whiskerRight (NatTrans.rightDerived α n) L =
      (adj.rightDerivedLocalizationUnitIso F n).hom ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L ≫
          (adj.rightDerivedLocalizationUnitIso G n).inv := by
  let u := adj.rightDerivedLocalizationUnitIso F n
  let v := adj.rightDerivedLocalizationUnitIso G n
  let a := whiskerRight (NatTrans.rightDerived α n) L
  let b := whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L
  have hs : u.hom ≫ b = a ≫ v.hom :=
    adj.rightDerivedLocalizationUnitIso_naturality F G α n
  change a = u.hom ≫ b ≫ v.inv
  calc
    a = (a ≫ v.hom) ≫ v.inv := by simp [Category.assoc]
    _ = (u.hom ≫ b) ≫ v.inv := by rw [← hs]
    _ = u.hom ≫ b ≫ v.inv := by simp only [Category.assoc]

/-- **Reflected-map conjugation.** For $α:F\to G$, $n\ge0$, put
$a=L\mathrm R^nα$, $b=L\mathrm R^n(RLα)$ and
$u_H:L\mathrm R^nH\cong L\mathrm R^n(RLH)$. Then $b=u_G\circ a\circ u_F^{-1}$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Unit naturality and the inverse source unit. -/
theorem rightDerived_localization_reflected_coefficient_eq
    (α : F ⟶ G) (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L =
      (adj.rightDerivedLocalizationUnitIso F n).inv ≫
        whiskerRight (NatTrans.rightDerived α n) L ≫
          (adj.rightDerivedLocalizationUnitIso G n).hom := by
  let u := adj.rightDerivedLocalizationUnitIso F n
  let v := adj.rightDerivedLocalizationUnitIso G n
  let a := whiskerRight (NatTrans.rightDerived α n) L
  let b := whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L
  have hs : u.hom ≫ b = a ≫ v.hom :=
    adj.rightDerivedLocalizationUnitIso_naturality F G α n
  change b = u.inv ≫ a ≫ v.hom
  calc
    b = u.inv ≫ (u.hom ≫ b) := by simp [Category.assoc]
    _ = u.inv ≫ (a ≫ v.hom) := by rw [hs]
    _ = u.inv ≫ a ≫ v.hom := by simp only [Category.assoc]

/-- **Invertibility after reflective insertion.** For $α:F\to G$,
$n\ge0$, $L\mathrm R^nα$ is invertible iff $L\mathrm R^n(RLα)$ is.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Conjugation by the invertible derived units. -/
theorem rightDerived_localization_coefficient_isIso_iff
    (α : F ⟶ G) (n : ℕ) :
    IsIso (whiskerRight (NatTrans.rightDerived α n) L) ↔
      IsIso (whiskerRight
        (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L) := by
  constructor
  · intro h
    letI := h
    rw [adj.rightDerived_localization_reflected_coefficient_eq F G α n]
    infer_instance
  · intro h
    letI := h
    rw [adj.rightDerived_localization_coefficient_eq F G α n]
    infer_instance

/-- **Pointwise invertibility after insertion.** For $α:F\to G$,
$n\ge0$, $X\in C$, $L((\mathrm R^nα)_X)$ is invertible iff
$L((\mathrm R^n(RLα))_X)$ is.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$F,G:C\to E$, $L:E\to D\dashv R$; $L$ left exact, $R$ fully faithful.

**Source.** Evaluation of unit conjugation at $X$. -/
theorem rightDerived_localization_coefficient_map_isIso_iff
    (α : F ⟶ G) (n : ℕ) (X : C) :
    IsIso (L.map ((NatTrans.rightDerived α n).app X)) ↔
      IsIso (L.map
        ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X)) := by
  let u := adj.rightDerivedLocalizationUnitIso F n
  let v := adj.rightDerivedLocalizationUnitIso G n
  have ha : L.map ((NatTrans.rightDerived α n).app X) =
      u.hom.app X ≫
        L.map ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) ≫
          v.inv.app X := by
    exact congrArg
      (fun τ : F.rightDerived n ⋙ L ⟶ G.rightDerived n ⋙ L => τ.app X)
      (adj.rightDerived_localization_coefficient_eq F G α n)
  have hb : L.map
      ((NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n).app X) =
      u.inv.app X ≫ L.map ((NatTrans.rightDerived α n).app X) ≫
        v.hom.app X := by
    exact congrArg
      (fun τ : (F ⋙ (L ⋙ R)).rightDerived n ⋙ L ⟶
          (G ⋙ (L ⋙ R)).rightDerived n ⋙ L => τ.app X)
      (adj.rightDerived_localization_reflected_coefficient_eq F G α n)
  constructor
  · intro h
    letI := h
    rw [hb]
    infer_instance
  · intro h
    letI := h
    rw [ha]
    infer_instance

end CategoryTheory.Adjunction
