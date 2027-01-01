/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.ActionNaturality

/-!
# Original face, cycle and homology characteristics of coefficient actions

The coefficient action keeps the literal coefficient-first tensor map in every degree.
It commutes with every face and the signed boundary, and its native cycle map retains
both the original cycle inclusion and the homology projection. Thus the action on a
represented homology class is computed on the original cycle, not on a chosen model.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {S : Type s} [Semiring S]
  (ρ : S →+* Module.End k M)
  (hl : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hr : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)

/-- Every term of the coefficient action is the existing coefficient tensor map. -/
theorem coefficientEndRingHom_f (s : S) (n : ℕ) :
    (((coefficientEndRingHom ρ hl hr s).asHom).f n).hom =
      linearMap (NonUnitalAlgHom.id k A) (ρ s) n :=
  mapInSameUniverse_f (NonUnitalAlgHom.id k A) (ρ s) (hl s) (hr s) n

/-- The original coefficient action commutes with each individual Hochschild face. -/
theorem coefficientEndRingHom_face (s : S) (n : ℕ) (i : Fin (n + 2)) :
    ((coefficientEndRingHom ρ hl hr s).asHom).f (n + 1) ≫ face k A M n i =
      face k A M n i ≫ ((coefficientEndRingHom ρ hl hr s).asHom).f n := by
  apply ModuleCat.hom_ext
  erw [ModuleCat.hom_comp
    (((coefficientEndRingHom ρ hl hr s).asHom).f (n + 1)) (face k A M n i),
    ModuleCat.hom_comp (face k A M n i)
      (((coefficientEndRingHom ρ hl hr s).asHom).f n)]
  erw [coefficientEndRingHom_f ρ hl hr s (n + 1),
    coefficientEndRingHom_f ρ hl hr s n,
    linearMap_face_comm (NonUnitalAlgHom.id k A) (ρ s) (hl s) (hr s) n i]
  rfl

/-- The signed differential is retained under the computed coefficient action. -/
theorem coefficientEndRingHom_boundary (s : S) (n : ℕ) :
    ((coefficientEndRingHom ρ hl hr s).asHom).f (n + 1) ≫ boundary k A M n =
      boundary k A M n ≫ ((coefficientEndRingHom ρ hl hr s).asHom).f n := by
  erw [← chainComplex_d k A M n,
    ((coefficientEndRingHom ρ hl hr s).asHom).comm (n + 1) n]
  rfl

/-- The actual cycle map keeps the original cycle inclusion and term action. -/
@[reassoc]
theorem coefficientEndRingHom_cycles_i (s : S) (n : ℕ) :
    HomologicalComplex.cyclesMap (coefficientEndRingHom ρ hl hr s).asHom n ≫
        (chainComplex k A M).iCycles n =
      (chainComplex k A M).iCycles n ≫ ((coefficientEndRingHom ρ hl hr s).asHom).f n :=
  HomologicalComplex.cyclesMap_i _ _

/-- The original homology projection intertwines the native cycle and homology actions. -/
@[reassoc]
theorem coefficientHomologyEndRingHom_homologyπ (s : S) (n : ℕ) :
    (chainComplex k A M).homologyπ n ≫ (coefficientHomologyEndRingHom ρ hl hr n s).asHom =
      HomologicalComplex.cyclesMap (coefficientEndRingHom ρ hl hr s).asHom n ≫
        (chainComplex k A M).homologyπ n := by
  change (chainComplex k A M).homologyπ n ≫
      HomologicalComplex.homologyMap (coefficientEndRingHom ρ hl hr s).asHom n = _
  exact HomologicalComplex.homologyπ_naturality _ _

/-- The computed action on each represented class is the class of the original cycle action. -/
theorem coefficientHomologyModule_homologyπ (s : S) (n : ℕ)
    (z : (chainComplex k A M).cycles n) :
    let x : homology k A M n := (chainComplex k A M).homologyπ n z
    letI : Module S (homology k A M n).carrier :=
      coefficientHomologyModule ρ hl hr n
    s • x =
      (chainComplex k A M).homologyπ n
        (HomologicalComplex.cyclesMap (coefficientEndRingHom ρ hl hr s).asHom n z) := by
  let x : homology k A M n := (chainComplex k A M).homologyπ n z
  letI : Module S (homology k A M n).carrier :=
    coefficientHomologyModule ρ hl hr n
  change (coefficientHomologyEndRingHom ρ hl hr n s).asHom.hom x = _
  exact congrArg (fun f => f.hom z) (coefficientHomologyEndRingHom_homologyπ ρ hl hr s n)

/-- The original homology inclusion also intertwines the computed opcycle action. -/
@[reassoc]
theorem coefficientHomologyEndRingHom_homologyι (s : S) (n : ℕ) :
    (coefficientHomologyEndRingHom ρ hl hr n s).asHom ≫ (chainComplex k A M).homologyι n =
      (chainComplex k A M).homologyι n ≫
        HomologicalComplex.opcyclesMap (coefficientEndRingHom ρ hl hr s).asHom n := by
  change HomologicalComplex.homologyMap (coefficientEndRingHom ρ hl hr s).asHom n ≫
    (chainComplex k A M).homologyι n = _
  exact HomologicalComplex.homologyι_naturality _ _

end ModuleCat.Algebra.Hochschild
