/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.PositiveTailHomologyMapFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ZMod.Basic

/-!
# Nonzero integral classes in native positive-tail comparisons

The complex has term ℤ in every nonnegative degree, incoming differential ×3 in degree
two and outgoing differential zero in degree one. Its native degree-one homology class
of 1 is detected by reduction modulo three. The decoder descends directly through native
homology; it is independent of the positive-tail comparison and its inverse.

The short-complex maps retain the zero third component at the endpoint and the identity
third component in positive degrees. The homology comparison sends the class of 1 to a
class decoded as 1, the class of 2 to a class decoded as 2, and the actual incoming boundary
3 to zero. The additive forgetful functor to abelian groups gives a second, nonzero client
of the functorial homology square.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex ChainComplex

namespace MathlibExtTest.PositiveTailNativeComparison

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev M : C := ModuleCat.of ℤ (ZMod 3)

private def three : Z ⟶ Z := (3 : ℕ) • 𝟙 Z

private def reduction : Z ⟶ M :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private lemma three_reduction_zero : three ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z : ℤ := x
  change (((3 : ℕ) • z : ℤ) : ZMod 3) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((3 : ℕ) • z) 3).2
    ⟨z, by simp only [nsmul_eq_mul]⟩

private def K : ChainComplex C ℕ where
  X _ := Z
  d i j := if i = 2 ∧ j = 1 then three else 0
  shape i j hij := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 2 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      change three ≫ (0 : Z ⟶ Z) = 0
      exact comp_zero
    · simp [h]

private lemma outgoing_zero : K.d 1 0 = 0 := rfl
private lemma incoming_three : K.d 2 1 = three := rfl
private abbrev T := K.restriction kernelTailEmbedding
private abbrev comparison := positiveRestrictionHomologyIso K outgoing_zero 0
private abbrev rowMap := positiveTailShortComplexMap K outgoing_zero 0

section NativeClassMaps

variable {D : Type*} [Category* D] [Abelian D]

private abbrev oneLift (L : ChainComplex D ℕ) (h : L.d 1 0 = 0) :
    L.X 1 ⟶ L.cycles 1 :=
  L.liftCycles (𝟙 (L.X 1)) 0
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    (by rw [Category.id_comp, h])

private lemma oneLift_i (L : ChainComplex D ℕ) (h : L.d 1 0 = 0) :
    oneLift L h ≫ L.iCycles 1 = 𝟙 (L.X 1) :=
  L.liftCycles_i _ _ _ _

private abbrev zeroLift (L : ChainComplex D ℕ) : L.X 0 ⟶ L.cycles 0 :=
  (ChainComplex.cycles₀Iso L).inv

private lemma zeroLift_i (L : ChainComplex D ℕ) :
    zeroLift L ≫ L.iCycles 0 = 𝟙 (L.X 0) :=
  (ChainComplex.cycles₀Iso L).inv_hom_id

private abbrev oneClassMap (L : ChainComplex D ℕ) (h : L.d 1 0 = 0) :
    L.X 1 ⟶ L.homology 1 := oneLift L h ≫ L.homologyπ 1

private abbrev tailClassMap (L : ChainComplex D ℕ) :
    L.X 1 ⟶ (L.restriction kernelTailEmbedding).homology 0 :=
  zeroLift (L.restriction kernelTailEmbedding) ≫
    (L.restriction kernelTailEmbedding).homologyπ 0

private lemma comparison_classMap (L : ChainComplex D ℕ) (h : L.d 1 0 = 0) :
    tailClassMap L ≫ (positiveRestrictionHomologyIso L h 0).hom = oneClassMap L h := by
  let P := L.restriction kernelTailEmbedding
  let θ : P.sc 0 ⟶ L.sc 1 := positiveTailShortComplexMap L h 0
  have hτ : θ.τ₂ = 𝟙 (L.X 1) := positiveTailShortComplexMap_τ₂ L h 0
  have hc : zeroLift P ≫ ShortComplex.cyclesMap θ = oneLift L h := by
    apply (cancel_mono (L.iCycles 1)).1
    change (zeroLift P ≫ ShortComplex.cyclesMap θ) ≫ (L.sc 1).iCycles =
      oneLift L h ≫ (L.sc 1).iCycles
    rw [Category.assoc, ShortComplex.cyclesMap_i]
    change zeroLift P ≫ (P.iCycles 0 ≫ θ.τ₂) = oneLift L h ≫ L.iCycles 1
    rw [← Category.assoc, zeroLift_i, Category.id_comp, hτ, oneLift_i]
  have he : (positiveRestrictionHomologyIso L h 0).hom = ShortComplex.homologyMap θ :=
    positiveTailHomologyIso_hom_eq L h 0
  have hp : tailClassMap L ≫ ShortComplex.homologyMap θ = oneClassMap L h := by
    change (zeroLift P ≫ (P.sc 0).homologyπ) ≫ ShortComplex.homologyMap θ =
      oneLift L h ≫ (L.sc 1).homologyπ
    rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc, hc]
    all_goals rfl
  exact (congrArg (fun f : P.homology 0 ⟶ L.homology 1 => tailClassMap L ≫ f) he).trans hp

private lemma incoming_classMap_zero (L : ChainComplex D ℕ) (h : L.d 1 0 = 0) :
    L.d 2 1 ≫ oneClassMap L h = 0 := by
  have hc : L.d 2 1 ≫ oneLift L h = L.toCycles 2 1 := by
    apply (cancel_mono (L.iCycles 1)).1
    simp only [Category.assoc, oneLift_i, Category.comp_id,
      HomologicalComplex.toCycles_i]
  exact (Category.assoc (L.d 2 1) (oneLift L h) (L.homologyπ 1)).symm.trans
    ((congrArg (fun f => f ≫ L.homologyπ 1) hc).trans
      (L.toCycles_comp_homologyπ 2 1))

end NativeClassMaps

private lemma reduction_boundary :
    (K.sc 1).toCycles ≫ (K.iCycles 1 ≫ reduction) = 0 := by
  let r : (K.sc 1).X₂ ⟶ M := reduction
  change (K.sc 1).toCycles ≫ ((K.sc 1).iCycles ≫ r) = 0
  rw [← Category.assoc, ShortComplex.toCycles_i]
  change K.d ((ComplexShape.down ℕ).prev 1) 1 ≫ r = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
    incoming_three]
  exact three_reduction_zero

private abbrev decoder : K.homology 1 ⟶ M :=
  (K.sc 1).descHomology (K.iCycles 1 ≫ reduction) reduction_boundary

private lemma oneClassMap_decoder : oneClassMap K outgoing_zero ≫ decoder = reduction := by
  let r : K.X 1 ⟶ M := reduction
  change (oneLift K outgoing_zero ≫ (K.sc 1).homologyπ) ≫
    (K.sc 1).descHomology (K.iCycles 1 ≫ r) _ = r
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc, oneLift_i,
    Category.id_comp]

private lemma comparison_decoder :
    tailClassMap K ≫ comparison.hom ≫ decoder = reduction := by
  have h := congrArg (fun f => f ≫ decoder) (comparison_classMap K outgoing_zero)
  simpa only [Category.assoc] using h.trans oneClassMap_decoder

private abbrev tailClass (x : ℤ) : T.homology 0 := (tailClassMap K).hom x

private lemma comparison_decode (x : ℤ) :
    decoder.hom (comparison.hom.hom (tailClass x)) = (x : ZMod 3) := by
  have h := ConcreteCategory.congr_hom comparison_decoder x
  change decoder.hom (comparison.hom.hom (tailClass x)) = reduction.hom x at h
  exact h

private lemma comparison_boundary : comparison.hom.hom (tailClass 3) = 0 := by
  have h := ConcreteCategory.congr_hom (incoming_classMap_zero K outgoing_zero) (1 : ℤ)
  change (oneClassMap K outgoing_zero).hom (three.hom (1 : ℤ)) = 0 at h
  have hc := ConcreteCategory.congr_hom (comparison_classMap K outgoing_zero) (3 : ℤ)
  change comparison.hom.hom (tailClass 3) = (oneClassMap K outgoing_zero).hom (3 : ℤ) at hc
  have hv : three.hom (1 : ℤ) = (3 : ℤ) := rfl
  exact hc.trans (by simpa only [hv] using h)

private abbrev F : C ⥤ AddCommGrpCat := forget₂ C AddCommGrpCat
private abbrev FK := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private lemma mapped_outgoing_zero : FK.d 1 0 = 0 :=
  mapHomologicalComplex_d_one_zero F K outgoing_zero
private abbrev FT := FK.restriction kernelTailEmbedding
private abbrev mappedComparison := positiveRestrictionHomologyIso FK mapped_outgoing_zero 0
private abbrev γ₁ := ((F.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 1).app K).hom

private lemma mapHomologyIso_π (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  calc
    _ = ((S.map F).homologyπ ≫ (h.map F).homologyIso.hom) ≫ F.map h.homologyIso.inv := by
      rw [h.mapHomologyIso_eq F]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    _ = ((h.map F).cyclesIso.hom ≫ F.map h.π) ≫ F.map h.homologyIso.inv :=
      congrArg (fun f => f ≫ F.map h.homologyIso.inv)
        ((h.map F).homologyπ_comp_homologyIso_hom)
    _ = (h.map F).cyclesIso.hom ≫ F.map (h.π ≫ h.homologyIso.inv) := by
      rw [Category.assoc, ← F.map_comp]
    _ = (h.map F).cyclesIso.hom ≫ F.map (h.cyclesIso.inv ≫ S.homologyπ) :=
      congrArg (fun f => (h.map F).cyclesIso.hom ≫ F.map f)
        h.π_comp_homologyIso_inv
    _ = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
      rw [h.mapCyclesIso_eq F]
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
        Category.assoc]

private lemma mapped_oneClassMap :
    oneClassMap FK mapped_outgoing_zero ≫ γ₁ = F.map (oneClassMap K outgoing_zero) := by
  letI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have hc : oneLift FK mapped_outgoing_zero ≫ ((K.sc 1).mapCyclesIso F).hom =
      F.map (oneLift K outgoing_zero) := by
    apply (cancel_mono (F.map (K.iCycles 1))).1
    change (oneLift FK mapped_outgoing_zero ≫ ((K.sc 1).mapCyclesIso F).hom) ≫
        F.map ((K.sc 1).iCycles) =
      F.map (oneLift K outgoing_zero) ≫ F.map ((K.sc 1).iCycles)
    rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
    change oneLift FK mapped_outgoing_zero ≫ FK.iCycles 1 =
      F.map (oneLift K outgoing_zero) ≫ F.map (K.iCycles 1)
    rw [oneLift_i, ← F.map_comp, oneLift_i, F.map_id]
    all_goals rfl
  change (oneLift FK mapped_outgoing_zero ≫ ((K.sc 1).map F).homologyπ) ≫
      ((K.sc 1).mapHomologyIso F).hom = F.map (oneLift K outgoing_zero ≫ K.homologyπ 1)
  rw [Category.assoc, mapHomologyIso_π, ← Category.assoc, hc, ← F.map_comp]
  all_goals rfl

private abbrev α₀ := HomologicalComplex.homologyMap ((positiveTailMapFunctorIso F).app K).hom 0
private abbrev γ₀ := ((F.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 0).app T).hom
private abbrev leftPath : FT.homology 0 ⟶ F.obj (K.homology 1) :=
  α₀ ≫ γ₀ ≫ F.map comparison.hom
private abbrev rightPath : FT.homology 0 ⟶ F.obj (K.homology 1) :=
  mappedComparison.hom ≫ γ₁
private abbrev forgottenDecoder : F.obj (K.homology 1) ⟶ F.obj M := F.map decoder

private lemma rightPath_decoder : tailClassMap FK ≫ rightPath ≫ forgottenDecoder =
    F.map reduction := by
  let r : K.X 1 ⟶ M := reduction
  have hDecode : oneClassMap K outgoing_zero ≫ decoder = r := oneClassMap_decoder
  have hPath : tailClassMap FK ≫ rightPath ≫ forgottenDecoder =
      F.map (oneClassMap K outgoing_zero ≫ decoder) := by
    calc
      _ = ((tailClassMap FK ≫ mappedComparison.hom) ≫ γ₁) ≫ F.map decoder := by
        simp only [rightPath, forgottenDecoder, Category.assoc]
      _ = (oneClassMap FK mapped_outgoing_zero ≫ γ₁) ≫ F.map decoder :=
        congrArg (fun f : FK.X 1 ⟶ FK.homology 1 => (f ≫ γ₁) ≫ F.map decoder)
          (comparison_classMap FK mapped_outgoing_zero)
      _ = F.map (oneClassMap K outgoing_zero) ≫ F.map decoder :=
        congrArg (fun f : FK.X 1 ⟶ F.obj (K.homology 1) => f ≫ F.map decoder) mapped_oneClassMap
      _ = F.map (oneClassMap K outgoing_zero ≫ decoder) :=
        (F.map_comp (oneClassMap K outgoing_zero) decoder).symm
  have hMapped : F.map (oneClassMap K outgoing_zero ≫ decoder) = F.map r :=
    congrArg (fun f : K.X 1 ⟶ M => F.map f) hDecode
  exact Eq.trans hPath hMapped

private lemma leftPath_decoder : tailClassMap FK ≫ leftPath ≫ forgottenDecoder =
    F.map reduction := by
  have h := positiveTailHomologyIso_map F K outgoing_zero 0
  change leftPath = rightPath at h
  exact (congrArg (fun f => tailClassMap FK ≫ f ≫ forgottenDecoder) h).trans rightPath_decoder

private abbrev forgottenTailClass : FT.homology 0 := (tailClassMap FK).hom (1 : ℤ)

private lemma forgotten_left_decode :
    forgottenDecoder.hom (leftPath.hom forgottenTailClass) = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom leftPath_decoder (1 : ℤ)
  change forgottenDecoder.hom (leftPath.hom forgottenTailClass) = ((1 : ℤ) : ZMod 3) at h
  exact h

example : ((positiveTailExplicitShortComplexMap K outgoing_zero 0).τ₂).hom (1 : ℤ) =
    (1 : ℤ) := rfl

example : ((positiveTailExplicitShortComplexMap K outgoing_zero 0).τ₃).hom (1 : ℤ) = 0 := rfl

example : ((positiveTailExplicitShortComplexMap K outgoing_zero 1).τ₃).hom (1 : ℤ) =
    (1 : ℤ) := rfl

example : rowMap.τ₁.hom (2 : ℤ) = (2 : ℤ) := by
  rw [positiveTailShortComplexMap_τ₁]
  rfl

example : decoder.hom (comparison.hom.hom (tailClass 1)) = 1 := comparison_decode 1

example : decoder.hom ((ShortComplex.homologyMap rowMap).hom (tailClass 2)) = 2 := by
  have he : comparison.hom = ShortComplex.homologyMap rowMap :=
    positiveTailHomologyIso_hom_eq K outgoing_zero 0
  have h := congrArg
    (fun f : T.homology 0 ⟶ K.homology 1 => decoder.hom (f.hom (tailClass 2))) he
  exact h.symm.trans (comparison_decode 2)

example : comparison.hom.hom (tailClass 3) = 0 := comparison_boundary

example : comparison.hom.hom (tailClass 1) ≠ 0 := by
  intro h
  have hd := comparison_decode (1 : ℤ)
  rw [h, map_zero] at hd
  exact (by decide : (0 : ZMod 3) ≠ 1) hd

example : forgottenDecoder.hom (leftPath.hom forgottenTailClass) = (1 : ZMod 3) :=
  forgotten_left_decode

example : forgottenDecoder.hom (rightPath.hom forgottenTailClass) = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom rightPath_decoder (1 : ℤ)
  change forgottenDecoder.hom (rightPath.hom forgottenTailClass) = ((1 : ℤ) : ZMod 3) at h
  exact h

example : forgottenTailClass ≠ 0 := by
  intro h
  have hd := forgotten_left_decode
  rw [h, map_zero, map_zero] at hd
  exact (by decide : (0 : ZMod 3) ≠ 1) hd

end MathlibExtTest.PositiveTailNativeComparison
