/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Maps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original ring-linear maps on native primary quotients

The quotient is by the actual native primary submodule with its original ring
structure. Native `mapQ` descends the original coefficient map, and its projection
characteristic retains the original module map. Zero descent is characterized
by the actual image entering the target primary support; no expected comparison
isomorphism or preservation premise is supplied.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v w z

variable (R : Type u) [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type z} [AddCommGroup P] [Module R P]

/-- The native primary quotient receives the original coefficient descent. -/
def integerPrimaryQuotientMap (p : ℤ) (u : M →ₗ[R] N) :
    M ⧸ integerPrimaryOverRing R M p →ₗ[R] N ⧸ integerPrimaryOverRing R N p :=
  (integerPrimaryOverRing R M p).mapQ (integerPrimaryOverRing R N p) u
    (fun x hx => integerPrimaryOverRing_map_mem R p u x hx)

/-- The descended coefficient retains the original quotient representative. -/
@[simp] theorem integerPrimaryQuotientMap_mkQ (p : ℤ) (u : M →ₗ[R] N) (x : M) :
    integerPrimaryQuotientMap R p u ((integerPrimaryOverRing R M p).mkQ x) =
      (integerPrimaryOverRing R N p).mkQ (u x) := by
  simp [integerPrimaryQuotientMap]

/-- The original quotient projection characteristic is retained exactly. -/
theorem integerPrimaryQuotientMap_comp_mkQ (p : ℤ) (u : M →ₗ[R] N) :
    (integerPrimaryQuotientMap R p u).comp (integerPrimaryOverRing R M p).mkQ =
      (integerPrimaryOverRing R N p).mkQ.comp u := by
  ext x
  simp

/-- Original identity coefficients descend identically on the actual primary quotient. -/
@[simp] theorem integerPrimaryQuotientMap_id (p : ℤ) :
    integerPrimaryQuotientMap R p (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  simp

/-- Original coefficient composition keeps its order on native primary quotients. -/
@[simp] theorem integerPrimaryQuotientMap_comp (p : ℤ) (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    integerPrimaryQuotientMap R p (v.comp u) =
      (integerPrimaryQuotientMap R p v).comp (integerPrimaryQuotientMap R p u) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  simp

/-- Original coefficient addition descends additively on the native quotient. -/
@[simp] theorem integerPrimaryQuotientMap_add (p : ℤ) (u v : M →ₗ[R] N) :
    integerPrimaryQuotientMap R p (u + v) =
      integerPrimaryQuotientMap R p u + integerPrimaryQuotientMap R p v := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  simp

/-- Original integer coefficient scalars descend unchanged on the native quotient. -/
@[simp] theorem integerPrimaryQuotientMap_zsmul (p : ℤ) (u : M →ₗ[R] N) (n : ℤ) :
    integerPrimaryQuotientMap R p (n • u) = n • integerPrimaryQuotientMap R p u := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  simp

/-- Zero quotient descent means the actual original image enters target primary support. -/
theorem integerPrimaryQuotientMap_eq_zero_iff (p : ℤ) (u : M →ₗ[R] N) :
    integerPrimaryQuotientMap R p u = 0 ↔ ∀ x : M, u x ∈ integerPrimaryOverRing R N p := by
  constructor
  · intro h x
    have H := LinearMap.congr_fun h ((integerPrimaryOverRing R M p).mkQ x)
    simpa using H
  · intro h
    ext x
    refine Quotient.inductionOn x ?_
    intro y
    simpa using h y

end Submodule
