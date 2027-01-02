/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finite projective coordinates

A finite projective module over a commutative ring has a finite family of vectors and dual
functionals reconstructing each element. Their extensions have the same reconstruction property
over every commutative algebra.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finite dual frame for a finite projective module. -/
theorem exists_frame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (v : Fin n → M) (l : Fin n → M →ₗ[R] R), ∀ x, ∑ i, l i x • v i = x := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun i ↦ f (b i), fun i ↦ (b.coord i).comp g, fun x ↦ ?_⟩
  calc
    _ = f (∑ i, b.repr (g x) i • b i) := by
      simp only [map_sum, map_smul, LinearMap.comp_apply, Module.Basis.coord_apply]
    _ = x := (congrArg f (b.sum_repr _)).trans (DFunLike.congr_fun hfg x)

/-- A finite dual frame reconstructs tensor-product elements after scalar extension by evaluating
the extended coordinates. -/
theorem frame_base {n : ℕ} (v : Fin n → M) (l : Fin n → M →ₗ[R] R)
    (hv : ∀ x, ∑ i, l i x • v i = x) (S : Type) [CommRing S] [Algebra R S] (y : S ⊗[R] M) :
    ∑ i, Module.Dual.baseChange S (l i) y ⊗ₜ[R] v i = y := by
  induction y using TensorProduct.inductionOn with
  | tmul s x =>
    conv_rhs => rw [← hv x, TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.Dual.baseChange_apply_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add y y' hy hy' => simp [TensorProduct.add_tmul, Finset.sum_add_distrib, hy, hy']

/-- Restrict from the principal open of the first element to that of the product. -/
def overlapL (a b : R) : Localization.Away a →ₐ[R] Localization.Away (a * b) where
  toRingHom := IsLocalization.Away.awayToAwayRight a b
  commutes' := IsLocalization.Away.awayToAwayRight_eq a b

/-- Restrict from the principal open of the second element to that of the product. -/
def overlapR (a b : R) : Localization.Away b →ₐ[R] Localization.Away (a * b) where
  toRingHom := IsLocalization.Away.awayToAwayLeft b a
  commutes' := IsLocalization.Away.awayToAwayLeft_eq b a

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
