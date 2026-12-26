/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.Alternating.RestrictScalars
public import MathlibExt.LinearAlgebra.ExteriorPower.Deletion
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change for exterior powers

This file constructs the canonical map from the scalar extension of an
exterior power to the exterior power of the scalar extension. It is natural for every module
and commutes with deletion. Its forward linear map agrees with Mathlib’s
exterior-power base-change equivalence, and its composition with the
homogeneous inclusion agrees with the exterior-algebra base-change map.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Function
open scoped TensorProduct

universe u v w z

namespace exteriorPower

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type w) [AddCommGroup M] [Module R M]

/-- A linear equivalence induces an equivalence on each exterior power. -/
def mapEquiv (n : ℕ) {N : Type z} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinearMap
    (map n e.toLinearMap)
    (map n e.symm.toLinearMap)
    (by ext x; simp [← map_comp])
    (by ext x; simp [← map_comp])

@[simp]
theorem mapEquiv_apply_ιMulti (n : ℕ) {N : Type z}
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (a : Fin n → M) :
    mapEquiv R M n e (ιMulti R n a) = ιMulti R n (e ∘ a) := by
  exact map_apply_ιMulti e.toLinearMap a

@[simp]
theorem mapEquiv_refl (n : ℕ) :
    mapEquiv R M n (LinearEquiv.refl R M) = LinearEquiv.refl R (⋀[R]^n M) := by
  apply LinearEquiv.toLinearMap_injective
  exact map_id

theorem mapEquiv_trans (n : ℕ)
    {N : Type z} [AddCommGroup N] [Module R N]
    {P : Type*} [AddCommGroup P] [Module R P]
    (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    mapEquiv R M n (e.trans f) =
      (mapEquiv R M n e).trans (mapEquiv R N n f) := by
  apply LinearEquiv.toLinearMap_injective
  exact map_comp e.toLinearMap f.toLinearMap

private def baseChangeAlternating (n : ℕ) :
    M [⋀^Fin n]→ₗ[R] (⋀[S]^n (S ⊗[R] M)) :=
  ((ιMulti S n (M := S ⊗[R] M)).restrictScalars (R := R)).compLinearMap
    (TensorProduct.mk R S M 1)

/-- The canonical map from the scalar extension of an exterior power to the
exterior power of the scalar extension. -/
@[no_expose]
def baseChangeMap (n : ℕ) :
    S ⊗[R] (⋀[R]^n M) →ₗ[S] (⋀[S]^n (S ⊗[R] M)) :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul S ((⋀[R]^n M) →ₗ[R] (⋀[S]^n (S ⊗[R] M)))).flip
      (alternatingMapLinearEquiv (baseChangeAlternating R S M n)))

@[simp]
theorem baseChangeMap_apply_tmul_ιMulti (n : ℕ) (s : S) (a : Fin n → M) :
    baseChangeMap R S M n (s ⊗ₜ[R] ιMulti R n a) =
      s • ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i) := by
  rw [baseChangeMap, TensorProduct.AlgebraTensorModule.lift_tmul]
  change s • alternatingMapLinearEquiv (baseChangeAlternating R S M n)
      (ιMulti R n a) = _
  rw [alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Let `R` and `S` be commutative rings with `S` an `R`-algebra, let `M` be an
`R`-module, and let `n : ℕ`. Let `P` be an additive commutative group with `R`- and
`S`-module structures forming a scalar tower `R → S → P`. If two `S`-linear maps from
`S ⊗[R] ⋀[R]^n M` to `P` agree on `s ⊗ₜ[R] ιMulti R n a` for every `s : S` and
`a : Fin n → M`, they are equal. -/
private theorem baseChange_linearMap_ext (n : ℕ) {P : Type*} [AddCommGroup P] [Module S P]
    [Module R P] [IsScalarTower R S P] {f g : S ⊗[R] (⋀[R]^n M) →ₗ[S] P}
    (h : ∀ (s : S) (a : Fin n → M),
      f (s ⊗ₜ[R] ιMulti R n a) = g (s ⊗ₜ[R] ιMulti R n a)) :
    f = g := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro s
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro a
  exact h s a

/-- Degree-zero normalization of the canonical exterior base-change map. -/
theorem baseChangeMap_zero :
    (zeroEquiv S (S ⊗[R] M)).toLinearMap.comp
        (baseChangeMap R S M 0) =
      (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp
        ((zeroEquiv R M).toLinearMap.baseChange S) := by
  apply baseChange_linearMap_ext
  intro s a
  change zeroEquiv S (S ⊗[R] M)
      (baseChangeMap R S M 0 (s ⊗ₜ[R] ιMulti R 0 a)) =
    TensorProduct.AlgebraTensorModule.rid R S S
      (((zeroEquiv R M).toLinearMap.baseChange S)
        (s ⊗ₜ[R] ιMulti R 0 a))
  rw [baseChangeMap_apply_tmul_ιMulti, map_smul,
    zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  simp

/-- Degree-one normalization of the canonical exterior base-change map. -/
theorem baseChangeMap_one :
    (oneEquiv S (S ⊗[R] M)).toLinearMap.comp
        (baseChangeMap R S M 1) =
      (oneEquiv R M).toLinearMap.baseChange S := by
  apply baseChange_linearMap_ext
  intro s a
  change oneEquiv S (S ⊗[R] M)
      (baseChangeMap R S M 1 (s ⊗ₜ[R] ιMulti R 1 a)) =
    ((oneEquiv R M).toLinearMap.baseChange S)
      (s ⊗ₜ[R] ιMulti R 1 a)
  rw [baseChangeMap_apply_tmul_ιMulti, map_smul, oneEquiv_ιMulti]
  change s • ((1 : S) ⊗ₜ[R] a 0) =
    s ⊗ₜ[R] oneEquiv R M (ιMulti R 1 a)
  rw [oneEquiv_ιMulti]
  change (s * 1) ⊗ₜ[R] a 0 = s ⊗ₜ[R] a 0
  rw [mul_one]

private theorem nativeBaseChangeEquiv_tmul_ιMulti (n : ℕ) (s : S) (a : Fin n → M) :
    ExteriorAlgebra.baseChangeEquiv R M S
        (s ⊗ₜ[R] ExteriorAlgebra.ιMulti R n a) =
      s • ExteriorAlgebra.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i) := by
  have hword : ∀ (k : ℕ) (v : Fin k → M),
      ExteriorAlgebra.baseChangeEquiv R M S
          ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ιMulti R k v) =
        ExteriorAlgebra.ιMulti S k (fun i => (1 : S) ⊗ₜ[R] v i) := by
    intro k
    induction k with
    | zero =>
        intro v
        rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply]
        change ExteriorAlgebra.baseChangeEquiv R M S (1 : S ⊗[R] ExteriorAlgebra R M) = 1
        exact map_one _
    | succ k ih =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
        rw [show (1 : S) ⊗ₜ[R]
            (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R k (Matrix.vecTail v)) =
          ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ι R (v 0)) *
            ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ιMulti R k (Matrix.vecTail v)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        rw [map_mul, ExteriorAlgebra.baseChangeEquiv_apply, ih]
        rfl
  rw [show s ⊗ₜ[R] ExteriorAlgebra.ιMulti R n a =
      s • ((1 : S) ⊗ₜ[R] ExteriorAlgebra.ιMulti R n a) by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  rw [map_smul, hword]

/-- The canonical exterior-power map is the homogeneous restriction of the
native exterior-algebra base-change isomorphism. -/
theorem baseChangeMap_inclusion (n : ℕ) :
    (⋀[S]^n (S ⊗[R] M)).subtype.comp (baseChangeMap R S M n) =
      (ExteriorAlgebra.baseChangeEquiv R M S).toLinearMap.comp
        ((⋀[R]^n M).subtype.baseChange S) := by
  apply baseChange_linearMap_ext
  intro s a
  change (baseChangeMap R S M n (s ⊗ₜ[R] ιMulti R n a) :
      ExteriorAlgebra S (S ⊗[R] M)) =
    ExteriorAlgebra.baseChangeEquiv R M S
      (s ⊗ₜ[R] ExteriorAlgebra.ιMulti R n a)
  rw [baseChangeMap_apply_tmul_ιMulti]
  change s • ExteriorAlgebra.ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i) = _
  exact (nativeBaseChangeEquiv_tmul_ιMulti R S M n s a).symm

/-- The equivalence has the original canonical map as its forward linear map. -/
@[simp]
theorem baseChangeEquiv_toLinearMap (n : ℕ) :
    (baseChangeEquiv R M S n).toLinearMap = baseChangeMap R S M n := by
  apply baseChange_linearMap_ext R S M n
  intro s a
  change baseChangeEquiv R M S n (s ⊗ₜ[R] ιMulti R n a) =
    baseChangeMap R S M n (s ⊗ₜ[R] ιMulti R n a)
  rw [baseChangeEquiv_tmul_ιMulti, baseChangeMap_apply_tmul_ιMulti]

/-- The inverse equivalence recovers the actual scalar-extended exterior word. -/
@[simp↓]
theorem baseChangeEquiv_symm_apply_smul_ιMulti
    (n : ℕ) (s : S) (a : Fin n → M) :
    (baseChangeEquiv R M S n).symm
        (s • ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i)) =
      s ⊗ₜ[R] ιMulti R n a := by
  rw [← baseChangeEquiv_tmul_ιMulti (R := R) s a]
  exact (baseChangeEquiv R M S n).symm_apply_apply _

/-- The inverse on an unscaled exterior word is the actual tensor of that word. -/
@[simp]
theorem baseChangeEquiv_symm_apply_ιMulti (n : ℕ) (a : Fin n → M) :
    (baseChangeEquiv R M S n).symm
        (ιMulti S n (fun i => (1 : S) ⊗ₜ[R] a i)) =
      (1 : S) ⊗ₜ[R] ιMulti R n a := by
  simpa only [one_smul] using
    baseChangeEquiv_symm_apply_smul_ιMulti R S M n (1 : S) a

/-- In degree zero the exterior base-change equivalence is the canonical
scalar-extension identification. -/
theorem baseChangeEquiv_zero :
    (baseChangeEquiv R M S 0).trans (zeroEquiv S (S ⊗[R] M)) =
      ((zeroEquiv R M).baseChange R S _ _).trans
        (TensorProduct.AlgebraTensorModule.rid R S S) := by
  apply LinearEquiv.toLinearMap_injective
  change (zeroEquiv S (S ⊗[R] M)).toLinearMap.comp (baseChangeEquiv R M S 0).toLinearMap = _
  rw [baseChangeEquiv_toLinearMap]
  exact baseChangeMap_zero R S M

/-- In degree one the exterior base-change equivalence is the base change of
the canonical degree-one equivalence. -/
theorem baseChangeEquiv_one :
    (baseChangeEquiv R M S 1).trans (oneEquiv S (S ⊗[R] M)) =
      (oneEquiv R M).baseChange R S _ _ := by
  apply LinearEquiv.toLinearMap_injective
  change (oneEquiv S (S ⊗[R] M)).toLinearMap.comp (baseChangeEquiv R M S 1).toLinearMap = _
  rw [baseChangeEquiv_toLinearMap]
  exact baseChangeMap_one R S M

/-- Naturality of the canonical exterior base-change map. -/
theorem baseChangeMap_naturality
    {N : Type z} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    baseChangeMap R S N n ∘ₗ (map n f).baseChange S =
      map n (f.baseChange S) ∘ₗ baseChangeMap R S M n := by
  apply baseChange_linearMap_ext
  intro s a
  change baseChangeMap R S N n
      (s ⊗ₜ[R] map n f (ιMulti R n a)) =
    map n (f.baseChange S)
      (baseChangeMap R S M n (s ⊗ₜ[R] ιMulti R n a))
  rw [map_apply_ιMulti, baseChangeMap_apply_tmul_ιMulti,
    baseChangeMap_apply_tmul_ιMulti, map_smul, map_apply_ιMulti]
  congr 2

/-- Exterior-power deletion commutes with scalar extension. -/
theorem baseChangeMap_deletion (n : ℕ) :
    (exteriorPower.deletion S (S ⊗[R] M) n).comp
        (baseChangeMap R S M (n + 1)) =
      (TensorProduct.map (baseChangeMap R S M n)
          (LinearMap.id (R := S) (M := S ⊗[R] M))).comp
        ((TensorProduct.AlgebraTensorModule.distribBaseChange
            R S (⋀[R]^n M) M).toLinearMap.comp
          ((exteriorPower.deletion R M n).baseChange S)) := by
  apply baseChange_linearMap_ext R S M (n + 1)
    (P := (⋀[S]^n (S ⊗[R] M)) ⊗[S] (S ⊗[R] M))
  intro s a
  change exteriorPower.deletion S (S ⊗[R] M) n
      (baseChangeMap R S M (n + 1)
        (s ⊗ₜ[R] exteriorPower.ιMulti R (n + 1) a)) =
    TensorProduct.map (baseChangeMap R S M n)
        (LinearMap.id (R := S) (M := S ⊗[R] M))
      (TensorProduct.AlgebraTensorModule.distribBaseChange
        R S (⋀[R]^n M) M
          (((exteriorPower.deletion R M n).baseChange S)
            (s ⊗ₜ[R] exteriorPower.ιMulti R (n + 1) a)))
  rw [baseChangeMap_apply_tmul_ιMulti, map_smul,
    exteriorPower.deletion_apply_ιMulti]
  simp only [LinearMap.baseChange_tmul,
    exteriorPower.deletion_apply_ιMulti, map_sum, TensorProduct.tmul_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hbalance :
      s ⊗ₜ[R] (((-1 : R) ^ i.val) •
        ((exteriorPower.ιMulti R n (a ∘ i.succAbove)) ⊗ₜ[R] a i)) =
      (algebraMap R S ((-1 : R) ^ i.val) * s) ⊗ₜ[R]
        ((exteriorPower.ιMulti R n (a ∘ i.succAbove)) ⊗ₜ[R] a i) := by
    rw [TensorProduct.tmul_smul]
    rw [← IsScalarTower.algebraMap_smul S ((-1 : R) ^ i.val)]
    rw [TensorProduct.smul_tmul']
    rw [smul_eq_mul]
  rw [hbalance, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply,
    baseChangeMap_apply_tmul_ιMulti]
  simp [TensorProduct.smul_tmul', smul_smul, mul_comm]
  congr 2

end exteriorPower
