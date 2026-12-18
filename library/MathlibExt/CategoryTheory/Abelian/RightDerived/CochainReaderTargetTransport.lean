/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality

/-!
# Exact target transport of cochain-to-derived readers

An original reader from the homology of a mapped complex to an ordinary
derived object transports through the canonical homology and derived
comparisons. Its degree and the derived degree are independent. The
original reader need not be invertible, and the complex need not be an
injective resolution. Cochain and target-coefficient squares retain
these same readers. Faithful targets preserve their nonzero witnesses.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} (c : ComplexShape I) (i : I)
  (F : C ⥤ D) [F.Additive]
  (U : D ⥤ E) [U.Additive] [U.PreservesHomology]
  (K : HomologicalComplex C c) (n : ℕ) (X : C)
  (r : ((F.mapHomologicalComplex c).obj K).homology i ⟶ (F.rightDerived n).obj X)

/-- Transport the original reader through its two canonical comparison maps. -/
def cochainDerivedReaderTargetTransport :
    (((F ⋙ U).mapHomologicalComplex c).obj K).homology i ⟶
      ((F ⋙ U).rightDerived n).obj X :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
      ((F.mapHomologicalComplex c).obj K)).hom ≫
    U.map r ≫ (F.rightDerivedCompIso U n).inv.app X

/-- The transported reader retains the original mapped reader after the derived comparison. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_comparison :
    cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (F.rightDerivedCompIso U n).hom.app X =
      ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
        ((F.mapHomologicalComplex c).obj K)).hom ≫ U.map r := by
  simp only [cochainDerivedReaderTargetTransport, Category.assoc,
    NatIso.inv_hom_id_app, Category.comp_id]

/-- An original homology witness transports through the inverse homology comparison. -/
def cochainReaderWitnessTargetTransport {W : D}
    (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) :
    U.obj W ⟶ (((F ⋙ U).mapHomologicalComplex c).obj K).homology i :=
  U.map x ≫ ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
    ((F.mapHomologicalComplex c).obj K)).inv

/-- The two original witnesses agree before any coordinate interpretation. -/
@[reassoc]
theorem cochainReaderWitnessTargetTransport_reader {W : D}
    (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) :
    cochainReaderWitnessTargetTransport c i F U K x ≫
        cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (F.rightDerivedCompIso U n).hom.app X = U.map (x ≫ r) := by
  rw [Category.assoc, cochainDerivedReaderTargetTransport_comparison]
  simp only [cochainReaderWitnessTargetTransport, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp]

/-- Faithful targets retain a nonzero original reader witness. -/
theorem cochainReaderWitnessTargetTransport_nonzero [U.Faithful] {W : D}
    (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) (hx : x ≫ r ≠ 0) :
    cochainReaderWitnessTargetTransport c i F U K x ≫
      cochainDerivedReaderTargetTransport c i F U K n X r ≠ 0 := by
  intro h
  have hu : U.map (x ≫ r) = 0 := by
    rw [← cochainReaderWitnessTargetTransport_reader c i F U K n X r x,
      ← Category.assoc, h, zero_comp]
  apply hx
  exact U.map_injective (by simpa only [Functor.map_zero] using hu)

/-- The transported reader is zero exactly when the original reader is zero. -/
theorem cochainDerivedReaderTargetTransport_eq_zero_iff [U.Faithful] :
    cochainDerivedReaderTargetTransport c i F U K n X r = 0 ↔ r = 0 := by
  constructor
  · intro h
    have hu : U.map r = 0 := by
      apply (cancel_epi ((HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app
        ((F.mapHomologicalComplex c).obj K)).hom).mp
      rw [comp_zero, ← cochainDerivedReaderTargetTransport_comparison c i F U K n X r,
        h, zero_comp]
    exact U.map_injective (by simpa only [Functor.map_zero] using hu)
  · rintro rfl
    simp only [cochainDerivedReaderTargetTransport, Functor.map_zero, comp_zero, zero_comp]

/-- Arbitrary target coefficients commute with the same cochain-to-derived reader. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_target_naturality
    (V : D ⥤ E) [V.Additive] [V.PreservesHomology] (τ : U ⟶ V) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ c).app ((F.mapHomologicalComplex c).obj K)) i ≫
        cochainDerivedReaderTargetTransport c i F V K n X r =
      cochainDerivedReaderTargetTransport c i F U K n X r ≫
        (NatTrans.rightDerived (whiskerLeft F τ) n).app X := by
  let KF := (F.mapHomologicalComplex c).obj K
  let bU := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app KF
  let bV := (HomologicalComplex.mapHomologyFunctorIso (c := c) i V).app KF
  let δ := (NatTrans.mapHomologicalComplex τ c).app KF
  have hb : HomologicalComplex.homologyMap δ i ≫ bV.hom =
      bU.hom ≫ τ.app (KF.homology i) :=
    HomologicalComplex.mapHomologyFunctorIso_naturality_transformation KF i U V τ
  have hr : τ.app (KF.homology i) ≫ V.map r =
      U.map r ≫ τ.app ((F.rightDerived n).obj X) := (τ.naturality r).symm
  have hd : τ.app ((F.rightDerived n).obj X) ≫ (F.rightDerivedCompIso V n).inv.app X =
      (F.rightDerivedCompIso U n).inv.app X ≫
        (NatTrans.rightDerived (whiskerLeft F τ) n).app X :=
    rightDerivedCompIso_inv_naturality_target_app F U V τ n X
  change HomologicalComplex.homologyMap δ i ≫
      (bV.hom ≫ V.map r ≫ (F.rightDerivedCompIso V n).inv.app X) =
    (bU.hom ≫ U.map r ≫ (F.rightDerivedCompIso U n).inv.app X) ≫ _
  exact (CommSq.mk hb).vert_comp
    ((CommSq.mk hr).vert_comp (CommSq.mk hd)) |>.w

/-- A genuine cochain/object reader square transports through the canonical comparisons. -/
@[reassoc]
theorem cochainDerivedReaderTargetTransport_square
    {L : HomologicalComplex C c} {Y : C} (f : K ⟶ L) (g : X ⟶ Y)
    (s : ((F.mapHomologicalComplex c).obj L).homology i ⟶ (F.rightDerived n).obj Y)
    (h : HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i ≫ s =
      r ≫ (F.rightDerived n).map g) :
    HomologicalComplex.homologyMap (((F ⋙ U).mapHomologicalComplex c).map f) i ≫
        cochainDerivedReaderTargetTransport c i F U L n Y s =
      cochainDerivedReaderTargetTransport c i F U K n X r ≫
        ((F ⋙ U).rightDerived n).map g := by
  apply (cancel_mono (F.rightDerivedCompIso U n).hom.app Y).mp
  rw [Category.assoc, cochainDerivedReaderTargetTransport_comparison]
  rw [Category.assoc, (F.rightDerivedCompIso U n).hom.naturality g, ← Category.assoc,
    cochainDerivedReaderTargetTransport_comparison, Category.assoc]
  let b := HomologicalComplex.mapHomologyFunctorIso (c := c) i U
  have hb := b.hom.naturality ((F.mapHomologicalComplex c).map f)
  change HomologicalComplex.homologyMap (((F ⋙ U).mapHomologicalComplex c).map f) i ≫
      b.hom.app ((F.mapHomologicalComplex c).obj L) =
    b.hom.app ((F.mapHomologicalComplex c).obj K) ≫
      U.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i) at hb
  rw [← Category.assoc, hb, Category.assoc, ← U.map_comp, h, U.map_comp]

end CategoryTheory.Functor
