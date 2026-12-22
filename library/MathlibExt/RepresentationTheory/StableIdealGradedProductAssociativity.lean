/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealPowerProducts
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Associativity of multiplication on ideal-power quotients

For a commutative `k`-algebra `R` and an ideal `I`, multiplication of the
quotients `I ^ n / I ^ (n + 1)` is associative after the equality
`(a + b) + c = a + (b + c)` identifies the output degrees. It also commutes
with the tensor symmetry after identifying `a + b` with `b + a`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR

namespace Representation.StableIdealPowerProducts

open scoped TensorProduct

variable (k : Type uK) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
  (I : Ideal R)

/-- Transport a quotient coefficient along equality of its ideal-power degree. -/
def gradedCast {a b : ℕ} (h : a = b) : gradedPiece k I a →ₗ[k] gradedPiece k I b := by
  subst b
  exact LinearMap.id

/-- The transport at a reflexive degree equality is the identity. -/
@[simp] theorem gradedCast_rfl (a : ℕ) :
    gradedCast k I (rfl : a = a) = LinearMap.id := rfl

/-- A degree transport sends a quotient representative to the transported representative. -/
@[simp] theorem gradedCast_mk {a b : ℕ} (h : a = b) (x : powerSubmodule k I a) :
    gradedCast k I h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (h ▸ x : powerSubmodule k I b) := by
  cases h
  rfl

/-- Transporting an ideal-power element preserves its value in the algebra. -/
@[simp] theorem gradedCast_representative_val {a b : ℕ} (h : a = b)
    (x : powerSubmodule k I a) :
    ((h ▸ x : powerSubmodule k I b) : R) = (x : R) := by
  cases h
  rfl

/-- Successive degree transports compose to the transport along the composite equality. -/
theorem gradedCast_trans {a b c : ℕ} (h : a = b) (h' : b = c) :
    (gradedCast k I h').comp (gradedCast k I h) = gradedCast k I (h.trans h') := by
  cases h
  cases h'
  rfl

/-- The two bracketings of ideal-power quotient multiplication agree through the tensor
 associator and the equality of their output degrees. -/
theorem gradedProduct_assoc (a b c : ℕ) :
    (gradedCast k I (Nat.add_assoc a b c)).comp
        ((gradedProduct k I (a + b) c).comp
          (TensorProduct.map (gradedProduct k I a b) LinearMap.id)) =
      (gradedProduct k I a (b + c)).comp
        ((TensorProduct.map LinearMap.id (gradedProduct k I b c)).comp
          (TensorProduct.assoc k (gradedPiece k I a) (gradedPiece k I b)
            (gradedPiece k I c)).toLinearMap) := by
  apply TensorProduct.ext_threefold
  intro x y z
  refine Submodule.Quotient.induction_on x ?_
  intro x
  refine Submodule.Quotient.induction_on y ?_
  intro y
  refine Submodule.Quotient.induction_on z ?_
  intro z
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.assoc_tmul, gradedProduct_mk_tmul, gradedCast_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simpa only [gradedCast_representative_val] using
    (mul_assoc (x : R) (y : R) (z : R))

/-- The coefficient product commutes with tensor symmetry; this is ordinary algebra
 commutativity in ideal degree. -/
theorem gradedProduct_comm (a b : ℕ) :
    (gradedCast k I (Nat.add_comm a b)).comp (gradedProduct k I a b) =
      (gradedProduct k I b a).comp
        (TensorProduct.comm k (gradedPiece k I a) (gradedPiece k I b)).toLinearMap := by
  apply TensorProduct.ext
  intro x y
  refine Submodule.Quotient.induction_on x ?_
  intro x
  refine Submodule.Quotient.induction_on y ?_
  intro y
  simp only [LinearMap.comp_apply, TensorProduct.comm_tmul, gradedProduct_mk_tmul,
    gradedCast_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simpa only [gradedCast_representative_val] using (mul_comm (x : R) (y : R))

end Representation.StableIdealPowerProducts
