/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.AffineLineBundle
public import MathlibExt.AlgebraicGeometry.GeometricallyIntegral
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.UniversalBundleObstructionCyclic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

@[expose] public noncomputable section

/-!
# Cyclic substitution on the parameter plane
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles
open _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

universe u

variable (k : Type u) [Field k]

-- The product of smooth integral and locally finite type integral schemes over an
-- algebraically closed field is integral.
theorem isIntegral_prod {k : Type u} [Field k] [IsAlgClosed k] (C T : Over (Spec (.of k)))
    [IsIntegral C.left] [Smooth C.hom] [IsIntegral T.left] [LocallyOfFiniteType T.hom] :
    IsIntegral (prod C T).left := by
  have : GeometricallyIntegral C.hom := .of_isIntegral_of_isAlgClosed C.hom
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have : IsIntegral (pullback C.hom T.hom) := inferInstance
  exact .of_isIso (Over.prodLeftIsoPullback C T).inv

-- The `m`-fold composite `(End.of f ^ m).asHom`, also `DivisorDynamics.iterateMap` for schemes
-- over a field. Recursion gives the unfolding needed for inverse images.
def iterHom {𝒞 : Type*} [Category 𝒞] {X : 𝒞} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | m + 1 => f ≫ iterHom f m

section Automorphism

variable {k} {ζ : k}

-- The polynomial substitution `u ↦ u`, `z ↦ ζ z`.
def torusPolyMap (ζ : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C ζ * MvPolynomial.X 1]

-- Cyclic substitution fixes the first coordinate.
theorem torusPolyMap_X0 (ζ : k) : torusPolyMap ζ (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [torusPolyMap]

-- Cyclic substitution rescales the second coordinate.
theorem torusPolyMap_X1 (ζ : k) : torusPolyMap ζ (MvPolynomial.X 1) =
    MvPolynomial.C ζ * MvPolynomial.X 1 := by
  simp [torusPolyMap]

-- Iteration rescales the second coordinate by the corresponding power.
theorem torusPolyMap_pow_X1 (m : ℕ) :
    (torusPolyMap ζ ^ m) (MvPolynomial.X 1) = MvPolynomial.C (ζ ^ m) * MvPolynomial.X 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_mul, torusPolyMap_X1,
      show torusPolyMap ζ (MvPolynomial.C (ζ ^ m)) = MvPolynomial.C (ζ ^ m) from
        MvPolynomial.aeval_C _ _, ← mul_assoc, ← map_mul, pow_succ]

-- All iterates fix the first coordinate.
theorem torusPolyMap_pow_X0 (m : ℕ) :
    (torusPolyMap ζ ^ m) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', AlgHom.mul_apply, ih, torusPolyMap_X0]

-- Iteration of an affine endomorphism corresponds to powers of the ring map.
theorem iterHom_spec_map {R : CommRingCat.{u}} (f : R →+* R) (m : ℕ) :
    iterHom (Spec.map (CommRingCat.ofHom f)) m = Spec.map (CommRingCat.ofHom (f ^ m)) := by
  induction m with
  | zero => exact (Spec.map_id _).symm
  | succ m ih =>
    rw [iterHom, ih, ← Spec.map_comp, pow_succ', RingHom.mul_def]
    rfl

end Automorphism

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
