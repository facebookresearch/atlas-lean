/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermExactTransport
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeExactCoefficientNaturality
public import Mathlib.CategoryTheory.Whiskering
public meta import Lean.Elab.Tactic.Omega

/-!
# Arbitrary exact-coefficient maps on the actual native cone homology sequence

An arbitrary transformation between exact additive coefficients gives an
actual morphism of the two mapped-cone six-term sequences. It uses the native
left whisker of the original sequence and the earned sequence comparison.
All six components are proved to be the original native homology maps:
four coefficient components and two actual cone-map components.

Identity and composition use the original coefficient order. No invertibility
of a coefficient, expected sequence map or desired component law is assumed.

Source: native whiskering, actual cone readers and exact homology naturality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex.NativeConeSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {I J : CochainComplex C ℤ}

private theorem sequenceIsoRightReturn {S T : ComposableArrows D 5} (e : S ≅ T)
    (i : Fin 6) : e.hom.app i ≫ e.inv.app i = 𝟙 _ := by
  simpa only [NatTrans.comp_app, NatTrans.id_app] using
    congrArg (fun a : S ⟶ S => a.app i) e.hom_inv_id

private theorem originalCoefficientHomology (τ : F ⟶ G) (K : CochainComplex C ℤ) (n : ℤ) :
    ((K.sc n).mapHomologyIso F).hom ≫ τ.app (K.homology n) ≫
        ((K.sc n).mapHomologyIso G).inv =
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n := by
  change ((K.sc n).mapHomologyIso F).hom ≫ τ.app (K.sc n).homology ≫
      ((K.sc n).mapHomologyIso G).inv =
        ShortComplex.homologyMap ((K.sc n).mapNatTrans τ)
  exact (ShortComplex.homologyMap_mapNatTrans (F := F) (G := G) (S := K.sc n) (τ := τ)).symm

private theorem originalConeCoefficientHomology (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    exactConeHomologyTransport F φ n ≫ τ.app ((mappingCone φ).homology n) ≫
        (exactConeSixTermTransportIso G φ n).inv.app (2 : Fin 6) =
      homologyMap (mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
        ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J)
        (N.naturality φ)) n := by
  let e := exactConeSixTermTransportIso G φ n
  let N := τ.mapHomologicalComplex (.up ℤ)
  let m := mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
    ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J) (N.naturality φ)
  have hi := sequenceIsoRightReturn e (2 : Fin 6)
  change exactConeHomologyTransport G φ n ≫ e.inv.app (2 : Fin 6) = 𝟙 _ at hi
  have hc : homologyMap m n ≫ exactConeHomologyTransport G φ n =
      exactConeHomologyTransport F φ n ≫ τ.app ((mappingCone φ).homology n) :=
    exactConeHomologyTransport_coefficient F G τ φ n
  change exactConeHomologyTransport F φ n ≫ τ.app ((mappingCone φ).homology n) ≫
      e.inv.app (2 : Fin 6) = homologyMap m n
  simpa only [Category.assoc, hi, Category.comp_id] using
    (congrArg (fun a => a ≫ e.inv.app (2 : Fin 6)) hc).symm

/-- **An arbitrary exact-coefficient transformation gives an actual native sequence morphism.**

For an original `φ : I ⟶ J`, integer `n` and arbitrary `τ : F ⟶ G` between
additive exact functors into the same independently universe-indexed abelian
category, use the actual `F` sequence Iso, the native left whisker of `τ`
with the original five-arrow sequence, and the inverse actual `G` sequence
Iso. The result is a morphism of the two native mapped-cone sequences.
No invertibility, expected sequence map or component agreement is a premise;
the six actual homology components are characterized below.

Source: native whiskering and earned original-target sequence transport. -/
def exactConeSixTermCoefficientMap (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    ComposableArrows.mk₅
        (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) n)
        (homologyMap (mappingCone.inr ((F.mapHomologicalComplex (.up ℤ)).map φ)) n)
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
          ((mappingCone.triangle ((F.mapHomologicalComplex (.up ℤ)).map φ)).mor₃)
          n (n + 1) (by omega))
        (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ) (n + 1))
        (homologyMap (mappingCone.inr ((F.mapHomologicalComplex (.up ℤ)).map φ)) (n + 1)) ⟶
      ComposableArrows.mk₅
        (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map φ) n)
        (homologyMap (mappingCone.inr ((G.mapHomologicalComplex (.up ℤ)).map φ)) n)
        ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftMap
          ((mappingCone.triangle ((G.mapHomologicalComplex (.up ℤ)).map φ)).mor₃)
          n (n + 1) (by omega))
        (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map φ) (n + 1))
        (homologyMap (mappingCone.inr ((G.mapHomologicalComplex (.up ℤ)).map φ)) (n + 1)) :=
  (exactConeSixTermTransportIso F φ n).hom ≫
    Functor.whiskerLeft
      (ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
          ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
        (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1))) τ ≫
      (exactConeSixTermTransportIso G φ n).inv

/-- **All six coefficient-sequence components are the actual original homology maps.**

For the same arbitrary `τ,φ,n`, put `N = τ_*` and let `m` be the native cone
map of its actual endpoint square. The sequence morphism has components
`Hⁿ(N_I), Hⁿ(N_J), Hⁿ(m), Hⁿ⁺¹(N_I), Hⁿ⁺¹(N_J), Hⁿ⁺¹(m)`.
The four ordinary components follow from native exact-functor homology
naturality, and the two cone components follow from the proved original
cone-reader rectangle. This identifies the actual maps without choosing
homology classes or assuming the displayed formulas.

Source: native homology of coefficient maps and original cone-reader naturality. -/
theorem exactConeSixTermCoefficientMap_components (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    let N := τ.mapHomologicalComplex (.up ℤ)
    let m := mappingCone.map ((F.mapHomologicalComplex (.up ℤ)).map φ)
      ((G.mapHomologicalComplex (.up ℤ)).map φ) (N.app I) (N.app J) (N.naturality φ)
    (exactConeSixTermCoefficientMap F G τ φ n).app (0 : Fin 6) = homologyMap (N.app I) n ∧
      (exactConeSixTermCoefficientMap F G τ φ n).app (1 : Fin 6) = homologyMap (N.app J) n ∧
      (exactConeSixTermCoefficientMap F G τ φ n).app (2 : Fin 6) = homologyMap m n ∧
      (exactConeSixTermCoefficientMap F G τ φ n).app (3 : Fin 6) = homologyMap (N.app I) (n + 1) ∧
      (exactConeSixTermCoefficientMap F G τ φ n).app (4 : Fin 6) = homologyMap (N.app J) (n + 1) ∧
      (exactConeSixTermCoefficientMap F G τ φ n).app (5 : Fin 6) = homologyMap m (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((I.sc n).mapHomologyIso F).hom ≫ τ.app (I.homology n) ≫
      ((I.sc n).mapHomologyIso G).inv = _
    exact originalCoefficientHomology F G τ I n
  · change ((J.sc n).mapHomologyIso F).hom ≫ τ.app (J.homology n) ≫
      ((J.sc n).mapHomologyIso G).inv = _
    exact originalCoefficientHomology F G τ J n
  · change exactConeHomologyTransport F φ n ≫ τ.app ((mappingCone φ).homology n) ≫
      (exactConeSixTermTransportIso G φ n).inv.app (2 : Fin 6) = _
    exact originalConeCoefficientHomology F G τ φ n
  · change ((I.sc (n + 1)).mapHomologyIso F).hom ≫ τ.app (I.homology (n + 1)) ≫
      ((I.sc (n + 1)).mapHomologyIso G).inv = _
    exact originalCoefficientHomology F G τ I (n + 1)
  · change ((J.sc (n + 1)).mapHomologyIso F).hom ≫ τ.app (J.homology (n + 1)) ≫
      ((J.sc (n + 1)).mapHomologyIso G).inv = _
    exact originalCoefficientHomology F G τ J (n + 1)
  · change exactConeHomologyTransport F φ (n + 1) ≫ τ.app ((mappingCone φ).homology (n + 1)) ≫
      (exactConeSixTermTransportIso G φ n).inv.app (5 : Fin 6) = _
    have h := originalConeCoefficientHomology F G τ φ (n + 1)
    exact h

/-- **The actual coefficient-sequence map retains the original-target sequence reader.**

For arbitrary `τ : F ⟶ G`, original `φ` and integer `n`, the coefficient
sequence map followed by the earned `G` sequence comparison equals the
earned `F` comparison followed by the native left whisker of `τ` on the
original cochain sequence. This is a square of the actual maps, including
their original homology objects; no square or coefficient Iso is a premise.

Source: native sequence-Iso inverse law in the actual coefficient-map definition. -/
theorem exactConeSixTermCoefficientMap_reader (τ : F ⟶ G) (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap F G τ φ n ≫ (exactConeSixTermTransportIso G φ n).hom =
      (exactConeSixTermTransportIso F φ n).hom ≫
        Functor.whiskerLeft
          (ComposableArrows.mk₅ (homologyMap φ n) (homologyMap (mappingCone.inr φ) n)
            ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
              ((mappingCone.triangle φ).mor₃) n (n + 1) (by omega))
            (homologyMap φ (n + 1)) (homologyMap (mappingCone.inr φ) (n + 1))) τ := by
  simp only [exactConeSixTermCoefficientMap, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **The actual coefficient-sequence map preserves the original identity transformation.**

For exact additive `F`, original `φ` and arbitrary integer `n`, the sequence
map of `𝟙 F` is the identity on the native mapped-cone sequence. Native
whiskering preserves identity and the two earned sequence Isos cancel;
neither the identity law nor invertibility of a coefficient is input data.

Source: native whiskering identity and actual sequence-Iso inverse law. -/
theorem exactConeSixTermCoefficientMap_id (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap F F (𝟙 F) φ n = 𝟙 _ := by
  simp only [exactConeSixTermCoefficientMap, Functor.whiskerLeft_id',
    Category.id_comp, Iso.hom_inv_id]

/-- **Actual coefficient-sequence maps preserve the original order of composition.**

For arbitrary `τ : F ⟶ G`, `υ : G ⟶ H`, original `φ` and integer `n`, where
all three coefficients are additive and exact between the same independent
abelian categories, the two actual sequence maps compose to the map of
`τ ≫ υ`. Native whiskering composes the original transformations and the
middle earned sequence Iso cancels. No coefficient is assumed invertible.

Source: native whiskering composition and actual sequence-Iso inverse pair. -/
theorem exactConeSixTermCoefficientMap_comp (τ : F ⟶ G) (υ : G ⟶ H)
    (φ : I ⟶ J) (n : ℤ) :
    exactConeSixTermCoefficientMap F G τ φ n ≫ exactConeSixTermCoefficientMap G H υ φ n =
      exactConeSixTermCoefficientMap F H (τ ≫ υ) φ n := by
  simp only [exactConeSixTermCoefficientMap, Functor.whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id_assoc]

end CochainComplex.NativeConeSequence
