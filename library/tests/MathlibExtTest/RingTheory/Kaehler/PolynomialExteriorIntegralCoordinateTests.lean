/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Kaehler.PolynomialExterior
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ordered polynomial differential coordinates over the integers

The coordinate indexed by the ordered variables `X₀,X₁` sends the reversed form
`dX₁ ∧ dX₀` to `-1`. The same two-variable polynomial algebra has degree-zero
coordinate `1` on the empty wedge, computed through the empty Jacobian determinant.
-/

noncomputable section

namespace PolynomialExteriorIntegralCoordinateTests

private abbrev A := MvPolynomial (Fin 2) ℤ
private abbrev Ω := KaehlerDifferential ℤ A

private def orderedVariables : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding)

private def reversedPolynomials : Fin 2 → A :=
  fun i => if i = 0 then MvPolynomial.X (1 : Fin 2) else MvPolynomial.X (0 : Fin 2)

private def reversedForm : ⋀[A]^2 Ω :=
  exteriorPower.ιMulti A 2 (fun i => KaehlerDifferential.D ℤ A (reversedPolynomials i))

example :
    KaehlerDifferential.mvPolynomialFormCoordinate ℤ (Fin 2) 2 orderedVariables
      reversedForm = (-1 : A) := by
  change KaehlerDifferential.mvPolynomialFormCoordinate ℤ (Fin 2) 2 orderedVariables
    (exteriorPower.ιMulti A 2 (fun i => KaehlerDifferential.D ℤ A (reversedPolynomials i))) = _
  rw [KaehlerDifferential.mvPolynomialFormCoordinate_differentials]
  have hOrder : Set.powersetCard.ofFinEmbEquiv.symm orderedVariables =
      (OrderIso.refl (Fin 2)).toOrderEmbedding :=
    Set.powersetCard.ofFinEmbEquiv.symm_apply_apply _
  rw [hOrder, Matrix.det_fin_two]
  change MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : A) *
      MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : A) -
      MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) : A) *
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) : A) = (-1 : A)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h01]
  simp only [MvPolynomial.pderiv_X_self, zero_mul, one_mul, zero_sub]

private def emptyEmbedding : Fin 0 ↪o Fin 2 where
  toFun := Fin.elim0
  inj' := by
    intro i
    exact Fin.elim0 i
  map_rel_iff' := by
    intro i
    exact Fin.elim0 i

private def emptyVariables : Set.powersetCard (Fin 2) 0 :=
  Set.powersetCard.ofFinEmbEquiv emptyEmbedding

private def emptyPolynomials : Fin 0 → A := Fin.elim0

private def emptyForm : ⋀[A]^0 Ω :=
  exteriorPower.ιMulti A 0 (fun i => KaehlerDifferential.D ℤ A (emptyPolynomials i))

example :
    KaehlerDifferential.mvPolynomialFormCoordinate ℤ (Fin 2) 0 emptyVariables
      emptyForm = (1 : A) := by
  change KaehlerDifferential.mvPolynomialFormCoordinate ℤ (Fin 2) 0 emptyVariables
    (exteriorPower.ιMulti A 0 (fun i => KaehlerDifferential.D ℤ A (emptyPolynomials i))) = _
  rw [KaehlerDifferential.mvPolynomialFormCoordinate_differentials]
  exact Matrix.det_isEmpty

end PolynomialExteriorIntegralCoordinateTests
