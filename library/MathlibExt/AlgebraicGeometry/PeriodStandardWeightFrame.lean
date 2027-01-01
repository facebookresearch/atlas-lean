/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Integral weight frames over the de Rham period ring

The source matrix acts on integral coordinates before the basis is transported
to the image of the standard map in the localized module.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open MathlibExt.LinearAlgebra.LocalizedLattices

/-- Native scalar extension fixes every source basis column in the standard integral lattice. -/
public def weightFrame (n : ℕ) (ρ : Representation E.field G n)
    (μ : Cocharacter E.field G) (W : WeightSplitting E.field G n ρ μ) :
    WeightFrame p C T L x G W := by
  let R := DeRhamPlus p T.affine.pair
  let K := FractionRing R x.value
  have hinj := IsLocalization.injective K (Submonoid.powers_le.mpr x.regular.mem_nonZeroDivisors)
  let e : (Fin n → R) ≃ₗ[R] standard R x.value n :=
    LinearEquiv.ofInjective (standardMap R x.value n) hinj.comp_left
  let g := Matrix.GeneralLinearGroup.map L.map W.basis
  let b := (Pi.basisFun R (Fin n)).map ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.trans e)
  have hbase : IsBaseChange K (standardMap R x.value n) :=
    (IsBaseChange.linearMap R K).finitePow (Fin n)
  have hfull : IsBaseChange K (standard R x.value n).subtype :=
    (IsBaseChange.iff_of_equiv_comm (f := standardMap R x.value n) e
      (LinearEquiv.refl K _) rfl).mp hbase
  refine ⟨{ module := standard R x.value n
            finite := Module.Finite.equiv e
            projective := Module.Projective.of_equiv' e
            rank := ?_
            full := hfull.equiv.bijective
            bounded := ⟨0, by simp [R]⟩ }, rfl, b, ?_⟩
  · intro q
    let bq := b.baseChange (Localization.AtPrime q.asIdeal)
    exact ⟨Module.Free.of_basis bq, by simpa using Module.finrank_eq_card_basis bq⟩
  · intro i j
    change algebraMap R K (g.val.mulVec (Pi.basisFun R (Fin n) i) j) = _
    rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
