/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PlaneSubstitution

@[expose] public noncomputable section

/-!
# Order along the first coordinate under cyclic substitution
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open MvPolynomial

universe u

variable {k : Type u} [Field k]

-- The order in the first variable.
def ordX0 (p : MvPolynomial (Fin 2) k) : ℕ := (finSuccEquiv k 1 p).natTrailingDegree

-- The order along the first coordinate is additive on nonzero products.
theorem ordX0_mul {p q : MvPolynomial (Fin 2) k} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordX0 (p * q) = ordX0 p + ordX0 q := by
  rw [ordX0, ordX0, ordX0, map_mul]
  exact Polynomial.natTrailingDegree_mul
    ((AddEquivClass.map_ne_zero_iff (f := finSuccEquiv k 1)).mpr hp)
    ((AddEquivClass.map_ne_zero_iff (f := finSuccEquiv k 1)).mpr hq)

-- The first coordinate has order one along its zero divisor.
theorem ordX0_X0 : ordX0 (X 0 : MvPolynomial (Fin 2) k) = 1 := by
  rw [ordX0, finSuccEquiv_X_zero, Polynomial.natTrailingDegree_X]

-- The order of a finite product of nonzero factors is the sum of their orders.
theorem ordX0_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin 2) k)
    (hp : ∀ i ∈ s, p i ≠ 0) : ordX0 (∏ i ∈ s, p i) = ∑ i ∈ s, ordX0 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ordX0, map_one,
      Polynomial.natTrailingDegree_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ordX0_mul (hp a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)]

-- Rescaling the variable of `k[X]` by `ζ`.
private def rescale1 (ζ : k) : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k :=
  aeval ![C ζ * X 0]

private theorem rescale1_comp {ζ ζ' : k} (h : ζ * ζ' = 1) :
    (rescale1 ζ).comp (rescale1 ζ') = AlgHom.id k _ := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [AlgHom.comp_apply, AlgHom.id_apply, rescale1, aeval_X, Matrix.cons_val_zero, map_mul,
    aeval_C, algebraMap_eq]
  rw [← mul_assoc, ← C_mul, mul_comm ζ' ζ, h, C_1, one_mul]

private theorem rescale1_injective {ζ : k} (hζ : ζ ≠ 0) : Function.Injective (rescale1 ζ) := by
  intro a b h
  have := congrArg (rescale1 ζ⁻¹) h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, rescale1_comp (inv_mul_cancel₀ hζ),
    AlgHom.id_apply, AlgHom.id_apply] at this

private theorem finSuccEquiv_torusPolyMap (ζ : k) (p : MvPolynomial (Fin 2) k) :
    finSuccEquiv k 1 (torusPolyMap ζ p) = (finSuccEquiv k 1 p).map (rescale1 ζ) := by
  have : (finSuccEquiv k 1).toAlgHom.comp (torusPolyMap ζ) =
      (Polynomial.mapAlgHom (rescale1 ζ)).comp (finSuccEquiv k 1).toAlgHom := by
    refine MvPolynomial.algHom_ext (Fin.cases ?_ (Fin.cases ?_ fun j ↦ j.elim0))
    · change finSuccEquiv k 1 (torusPolyMap ζ (X 0)) =
        Polynomial.map (rescale1 ζ).toRingHom (finSuccEquiv k 1 (X 0))
      rw [torusPolyMap_X0, finSuccEquiv_X_zero, Polynomial.map_X]
    · change finSuccEquiv k 1 (torusPolyMap ζ (X 1)) =
        Polynomial.map (rescale1 ζ).toRingHom (finSuccEquiv k 1 (X (0 : Fin 1).succ))
      rw [torusPolyMap_X1, map_mul, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
        finSuccEquiv_X_succ, Polynomial.map_C, ← algebraMap_eq, AlgEquiv.commutes,
        Polynomial.algebraMap_apply, ← Polynomial.C_mul]
      congr 1
      simp [rescale1]
  exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (MvPolynomial (Fin 1) k) ↦ φ p)
    this

private theorem ordX0_torusPolyMap {ζ : k} (hζ : ζ ≠ 0) (p : MvPolynomial (Fin 2) k) :
    ordX0 (torusPolyMap ζ p) = ordX0 p := by
  rw [ordX0, ordX0, finSuccEquiv_torusPolyMap]
  have hs : ((finSuccEquiv k 1 p).map
      (rescale1 ζ : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) k)).support =
      (finSuccEquiv k 1 p).support := by
    have h : Function.Injective
        ((rescale1 ζ : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin 1) k)) :=
      rescale1_injective hζ
    exact Polynomial.support_map_of_injective _ h
  have key : ∀ P Q : Polynomial (MvPolynomial (Fin 1) k), P.support = Q.support →
      P.natTrailingDegree = Q.natTrailingDegree := by
    intro P Q h
    simp only [Polynomial.natTrailingDegree, Polynomial.trailingDegree, h]
  exact key _ _ hs

private theorem torusPolyMap_comp {ζ ζ' : k} (h : ζ * ζ' = 1) :
    (torusPolyMap ζ).comp (torusPolyMap ζ') = AlgHom.id k _ := by
  refine MvPolynomial.algHom_ext (Fin.cases ?_ (Fin.cases ?_ fun j ↦ j.elim0))
  · change torusPolyMap ζ (torusPolyMap ζ' (X 0)) = X 0
    rw [torusPolyMap_X0, torusPolyMap_X0]
  · change torusPolyMap ζ (torusPolyMap ζ' (X 1)) = X 1
    rw [torusPolyMap_X1, map_mul, torusPolyMap_X1, ← algebraMap_eq, AlgHom.commutes,
      algebraMap_eq, ← mul_assoc, ← C_mul, mul_comm ζ' ζ, h, C_1, one_mul]

private theorem torusPolyMap_injective {ζ : k}
    (hζ : ζ ≠ 0) : Function.Injective (torusPolyMap ζ) := by
  intro a b hab
  have := congrArg (torusPolyMap ζ⁻¹) hab
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, torusPolyMap_comp (inv_mul_cancel₀ hζ),
    AlgHom.id_apply, AlgHom.id_apply] at this

-- Cyclic substitution by a nonzero scalar preserves order under iteration.
theorem ordX0_pow_torusPolyMap {ζ : k} (hζ : ζ ≠ 0) (i : ℕ) (p : MvPolynomial (Fin 2) k) :
    ordX0 ((torusPolyMap ζ ^ i) p) = ordX0 p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', AlgHom.mul_apply, ordX0_torusPolyMap hζ, ih]

-- Iterated substitution by a nonzero scalar preserves nonzero polynomials.
theorem pow_torusPolyMap_ne_zero {ζ : k} (hζ : ζ ≠ 0) (i : ℕ) {p : MvPolynomial (Fin 2) k}
    (hp : p ≠ 0) : (torusPolyMap ζ ^ i) p ≠ 0 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [pow_succ', AlgHom.mul_apply]
    exact fun h0 ↦ ih (torusPolyMap_injective hζ (h0.trans (map_zero _).symm))

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
