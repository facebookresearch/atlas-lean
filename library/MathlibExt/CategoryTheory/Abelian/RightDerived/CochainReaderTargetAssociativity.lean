/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderTargetTransport

/-!
# Associativity of exact target transport for original cochain readers

Transporting an arbitrary original reader through two exact targets agrees
with transport through their composite. The same identity holds for the
original homology witnesses and their composed derived readers. The two
cochain and ordinary derived degrees remain independent throughout.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uA vA uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {I : Type uI} (c : ComplexShape I) (i : I)
  (F : C ⥤ D) [F.Additive]
  (U : D ⥤ E) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  (V : E ⥤ A) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  (K : HomologicalComplex C c) (n : ℕ) (X : C)
  (r : ((F.mapHomologicalComplex c).obj K).homology i ⟶ (F.rightDerived n).obj X)

/-- The original cochain reader has the same transport through two successive targets. -/
theorem cochainDerivedReaderTargetTransport_comp :
    cochainDerivedReaderTargetTransport c i F (U ⋙ V) K n X r =
      cochainDerivedReaderTargetTransport c i (F ⋙ U) V K n X
        (cochainDerivedReaderTargetTransport c i F U K n X r) := by
  let KF := (F.mapHomologicalComplex c).obj K
  let KFU := (U.mapHomologicalComplex c).obj KF
  let bU := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app KF
  let bV := (HomologicalComplex.mapHomologyFunctorIso (c := c) i V).app KFU
  let bUV := (HomologicalComplex.mapHomologyFunctorIso (c := c) i (U ⋙ V)).app KF
  have hb : bUV.hom = bV.hom ≫ V.map bU.hom :=
    ShortComplex.mapHomologyIso_comp_hom_of_exact U V (KF.sc i)
  apply (cancel_mono (F.rightDerivedCompIso (U ⋙ V) n).hom.app X).mp
  rw [cochainDerivedReaderTargetTransport_comparison,
    rightDerivedCompIso_comp_hom_app F U V n X]
  rw [← Category.assoc, cochainDerivedReaderTargetTransport_comparison]
  change bUV.hom ≫ V.map (U.map r) =
    (bV.hom ≫ V.map (cochainDerivedReaderTargetTransport c i F U K n X r)) ≫
      V.map ((F.rightDerivedCompIso U n).hom.app X)
  simpa only [hb, Category.assoc, ← V.map_comp] using
    congrArg (fun h => bV.hom ≫ V.map h)
      (cochainDerivedReaderTargetTransport_comparison c i F U K n X r).symm

/-- An original homology witness has the same two-stage target lift. -/
theorem cochainReaderWitnessTargetTransport_comp {W : D}
    (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) :
    cochainReaderWitnessTargetTransport c i F (U ⋙ V) K x =
      cochainReaderWitnessTargetTransport c i (F ⋙ U) V K
        (cochainReaderWitnessTargetTransport c i F U K x) := by
  let KF := (F.mapHomologicalComplex c).obj K
  let KFU := (U.mapHomologicalComplex c).obj KF
  let bU := (HomologicalComplex.mapHomologyFunctorIso (c := c) i U).app KF
  let bV := (HomologicalComplex.mapHomologyFunctorIso (c := c) i V).app KFU
  let bUV := (HomologicalComplex.mapHomologyFunctorIso (c := c) i (U ⋙ V)).app KF
  have hb : bUV.hom = bV.hom ≫ V.map bU.hom :=
    ShortComplex.mapHomologyIso_comp_hom_of_exact U V (KF.sc i)
  have hi : bUV.inv = V.map bU.inv ≫ bV.inv := by
    have he : bUV = bV ≪≫ V.mapIso bU := by
      apply Iso.ext
      simpa only [Iso.trans_hom, Functor.mapIso_hom] using hb
    simpa only [Iso.trans_inv, Functor.mapIso_inv] using congrArg Iso.inv he
  change V.map (U.map x) ≫ bUV.inv =
    V.map (U.map x ≫ bU.inv) ≫ bV.inv
  rw [hi, V.map_comp, Category.assoc]

/-- Both transport paths retain the same original witness-reader composite. -/
@[reassoc]
theorem cochainReaderWitnessTargetTransport_comp_reader {W : D}
    (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) :
    cochainReaderWitnessTargetTransport c i (F ⋙ U) V K
        (cochainReaderWitnessTargetTransport c i F U K x) ≫
        cochainDerivedReaderTargetTransport c i (F ⋙ U) V K n X
          (cochainDerivedReaderTargetTransport c i F U K n X r) ≫
        (F.rightDerivedCompIso (U ⋙ V) n).hom.app X =
      V.map (U.map (x ≫ r)) := by
  rw [← cochainReaderWitnessTargetTransport_comp,
    ← cochainDerivedReaderTargetTransport_comp]
  exact cochainReaderWitnessTargetTransport_reader c i F (U ⋙ V) K n X r x

/-- Faithful two-stage target changes do not kill an original nonzero reader witness. -/
theorem cochainReaderWitnessTargetTransport_comp_nonzero [U.Faithful] [V.Faithful]
    {W : D} (x : W ⟶ ((F.mapHomologicalComplex c).obj K).homology i) (hx : x ≫ r ≠ 0) :
    cochainReaderWitnessTargetTransport c i (F ⋙ U) V K
        (cochainReaderWitnessTargetTransport c i F U K x) ≫
      cochainDerivedReaderTargetTransport c i (F ⋙ U) V K n X
        (cochainDerivedReaderTargetTransport c i F U K n X r) ≠ 0 := by
  rw [← cochainReaderWitnessTargetTransport_comp,
    ← cochainDerivedReaderTargetTransport_comp]
  exact cochainReaderWitnessTargetTransport_nonzero c i F (U ⋙ V) K n X r x hx

end CategoryTheory.Functor
