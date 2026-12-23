/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PeriodGroupWeightSplitting
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Weights of a diagonal action over the rationals

We realize the multiplicative group as the spectrum of its Laurent Hopf algebra and act by
`diag(u⁻¹, u²)`. The sorted weights returned by the splitting must be `2, -1`.
-/

noncomputable section

namespace PeriodGroupWeightSplittingTest

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open WantedExt.AlgebraicGeometry.PeriodGroupPositions (weightSplitting)

private abbrev Torus := (Spec (.of (LaurentPolynomial ℚ))).asOver (Spec (.of ℚ))

private def evalEquiv (R : CommAlgCat.{0} ℚ) : Rˣ ≃ WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R) :=
  (zpowersHom _).trans (MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans
    ((AddMonoidAlgebra.lift ℚ R ℤ).trans (WithConv.equiv _).symm))

private theorem eval_T (R : CommAlgCat.{0} ℚ) (u : Rˣ) (m : ℤ) :
    (evalEquiv R u).ofConv (T m) = (u ^ m).val :=
  AddMonoidAlgebra.lift_of _ (Multiplicative.ofAdd m)

private def torusPoints (R : CommAlgCat.{0} ℚ) : Rˣ ≃* (groups ℚ Torus).obj R :=
  MulEquiv.trans (show Rˣ ≃* WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R) from
    { evalEquiv R with
      map_mul' := by
        intro u v
        apply WithConv.ofConv_injective
        apply AddMonoidAlgebra.algHom_ext
        · intro m
          change (evalEquiv R (u * v)).ofConv (T m) = (evalEquiv R u * evalEquiv R v) (T m)
          simp [AlgHom.convMul_apply, eval_T, mul_zpow]
        · exact Subsingleton.elim _ _ }) Spec.mapMulEquiv

private def torusIso : unitGroups ℚ ≅ groups ℚ Torus :=
  NatIso.ofComponents (fun R ↦ (torusPoints R).toGrpIso) fun {R S} f ↦ by
    apply ConcreteCategory.hom_ext
    intro u
    change Rˣ at u
    apply Over.OverMorphism.ext
    have he : (evalEquiv S (Units.map f.hom.toMonoidHom u)).ofConv =
        f.hom.comp (evalEquiv R u).ofConv := by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        change (evalEquiv S _).ofConv (T m) = f.hom ((evalEquiv R u).ofConv (T m))
        rw [eval_T, eval_T, ← map_zpow]
        rfl
      · exact Subsingleton.elim _ _
    change Spec.map (CommRingCat.ofHom
      (evalEquiv S (Units.map f.hom.toMonoidHom u)).ofConv.toRingHom) =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (evalEquiv R u).ofConv.toRingHom)
    rw [he, ← Spec.map_comp]
    rfl

private abbrev weights : Fin 2 → ℤ := ![-1, 2]

private def entries (R : CommAlgCat.{0} ℚ) : Rˣ →* (Fin 2 → R) where
  toFun u i := (u ^ weights i).val
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_zpow]

private def diagonalAction : unitGroups ℚ ⟶ linearGroups ℚ 2 where
  app R := GrpCat.ofHom <| (Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp
    (entries R).toHomUnits
  naturality {R S} f := by
    apply ConcreteCategory.hom_ext
    intro u
    change Rˣ at u
    apply Units.ext
    ext i j
    change Matrix.diagonal (fun k ↦ ((Units.map f.hom.toMonoidHom u) ^ weights k).val) i j =
      f.hom (Matrix.diagonal (fun k ↦ (u ^ weights k).val) i j)
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← map_zpow]
      rfl
    · simp [h]

private abbrev result := weightSplitting ℚ Torus 2 (torusIso.inv ≫ diagonalAction) torusIso.hom

private theorem trace_weights (R : CommAlgCat.{0} ℚ) (u : Rˣ) :
    ∑ i, (u ^ weights i).val = ∑ i, (u ^ result.weight i).val := by
  have hc : (torusIso.inv.app R).hom ((torusIso.hom.app R).hom u) = u :=
    (torusPoints R).symm_apply_apply u
  have h := result.matrix_normalized R u
  change ((diagonalAction.app R).hom ((torusIso.inv.app R).hom ((torusIso.hom.app R).hom u)) :
    GL (Fin 2) R).val = _ at h
  rw [hc, map_inv] at h
  simpa only [Matrix.trace_units_conj, Matrix.trace_diagonal] using
    congrArg Matrix.trace (show Matrix.diagonal (fun i ↦ (u ^ weights i).val) = _ from h)

-- The input order is increasing; the implementation must return the opposite order.
example : result.weight 0 = 2 ∧ result.weight 1 = -1 := by
  let gen := (AddMonoidAlgebra.of ℚ ℤ).toHomUnits (Multiplicative.ofAdd 1)
  have hp (m : ℤ) : (gen ^ m).val = (T m : LaurentPolynomial ℚ) := by
    dsimp only [gen]
    rw [← map_zpow]
    change T _ = T _
    simp
  have ht := trace_weights (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) gen
  simp only [Fin.sum_univ_two, hp] at ht
  have coeff (m : ℤ) := congrArg (fun p : LaurentPolynomial ℚ ↦ p.coeff m) ht
  have occurs (m : ℤ) (hm : m = -1 ∨ m = 2) : result.weight 0 = m ∨ result.weight 1 = m := by
    by_contra! h
    have he := coeff m
    rcases hm with rfl | rfl <;> norm_num [weights, T_apply, h.1, h.2] at he
  have hd := result.dominant (show (0 : Fin 2) ≤ 1 by decide)
  rcases occurs (-1) (Or.inl rfl) with h | h <;> rcases occurs 2 (Or.inr rfl) with h' | h' <;>
    omega

end PeriodGroupWeightSplittingTest
