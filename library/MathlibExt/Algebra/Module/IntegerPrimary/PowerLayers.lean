/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.StageKernels
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original finite integer power layers and coefficient maps

The actual layer is the quotient of an original successor power kernel by the
previous kernel pulled back along its native subtype. The original integer
scalar kills this quotient. Original ring-linear maps preserve both kernels
and descend by native `mapQ`; their original quotient characteristic and
composition order remain explicit.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v w z

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The previous original power kernel pulled back to the successor kernel. -/
def integerPowerLayerSubmodule (p : ℤ) (r : ℕ) :
    Submodule R (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker :=
  ((p ^ r • (LinearMap.id : M →ₗ[R] M)).ker).comap
    (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker.subtype

/-- The original finite power layer is its native quotient. -/
abbrev integerPowerLayer (p : ℤ) (r : ℕ) :=
  (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker ⧸ integerPowerLayerSubmodule R M p r

/-- The previous original kernel has the native pulled-back subtype chart. -/
def integerPowerLayerPreviousEquiv (p : ℤ) (r : ℕ) :
    integerPowerLayerSubmodule R M p r ≃ₗ[R] (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker :=
  comapSubtypeEquivOfLe (integerPrimaryStage_mono R M p (Nat.le_succ r))

/-- The original scalar sends each successor-kernel element into the previous kernel. -/
theorem integerPowerLayer_smul_mem (p : ℤ) (r : ℕ)
    (x : (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker) :
    p • x ∈ integerPowerLayerSubmodule R M p r := by
  change p ^ r • (p • (x : M)) = 0
  rw [← mul_smul, ← pow_succ]
  exact x.property

/-- The actual original scalar annihilates every element of the native power layer. -/
theorem integerPowerLayer_annihilated (p : ℤ) (r : ℕ) (x : integerPowerLayer R M p r) :
    p • x = 0 := by
  refine Quotient.inductionOn x ?_
  intro y
  have H := integerPowerLayer_smul_mem R M p r y
  change p • ((integerPowerLayerSubmodule R M p r).mkQ y) = 0
  rw [← (integerPowerLayerSubmodule R M p r).mkQ.toAddMonoidHom.map_zsmul p y]
  simpa using H

/-- The original scalar operator on the actual power layer vanishes. -/
theorem integerPowerLayer_scalar_zero (p : ℤ) (r : ℕ) :
    p • (LinearMap.id : integerPowerLayer R M p r →ₗ[R] integerPowerLayer R M p r) = 0 := by
  ext x
  exact integerPowerLayer_annihilated R M p r x

variable {M}
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type z} [AddCommGroup P] [Module R P]

/-- The original coefficient map restricts to the original finite scalar-power kernel. -/
def integerPowerKernelMap (p : ℤ) (r : ℕ) (u : M →ₗ[R] N) :
    (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker →ₗ[R]
      (p ^ r • (LinearMap.id : N →ₗ[R] N)).ker :=
  (u.domRestrict (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker).codRestrict
    (p ^ r • (LinearMap.id : N →ₗ[R] N)).ker (fun x => by
      change p ^ r • u (x : M) = 0
      rw [← u.toAddMonoidHom.map_zsmul (p ^ r) (x : M), x.property, map_zero])

/-- The native kernel restriction retains the original coefficient value. -/
@[simp] theorem integerPowerKernelMap_apply (p : ℤ) (r : ℕ) (u : M →ₗ[R] N)
    (x : (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker) :
    (integerPowerKernelMap R p r u x : N) = u (x : M) := rfl

/-- The original successor-kernel map preserves the actual previous-kernel pullback. -/
theorem integerPowerKernelMap_layer_mem (p : ℤ) (r : ℕ) (u : M →ₗ[R] N)
    (x : (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker)
    (hx : x ∈ integerPowerLayerSubmodule R M p r) :
    integerPowerKernelMap R p (r + 1) u x ∈ integerPowerLayerSubmodule R N p r := by
  change p ^ r • (x : M) = 0 at hx
  change p ^ r • u (x : M) = 0
  rw [← u.toAddMonoidHom.map_zsmul (p ^ r) (x : M), hx, map_zero]

/-- The original coefficient map descends to the actual native finite power layer. -/
def integerPowerLayerMap (p : ℤ) (r : ℕ) (u : M →ₗ[R] N) :
    integerPowerLayer R M p r →ₗ[R] integerPowerLayer R N p r :=
  (integerPowerLayerSubmodule R M p r).mapQ (integerPowerLayerSubmodule R N p r)
    (integerPowerKernelMap R p (r + 1) u)
    (fun x hx => integerPowerKernelMap_layer_mem R p r u x hx)

/-- The actual layer quotient retains the original successor-kernel coefficient map. -/
@[simp] theorem integerPowerLayerMap_mkQ (p : ℤ) (r : ℕ) (u : M →ₗ[R] N)
    (x : (p ^ (r + 1) • (LinearMap.id : M →ₗ[R] M)).ker) :
    integerPowerLayerMap R p r u ((integerPowerLayerSubmodule R M p r).mkQ x) =
      (integerPowerLayerSubmodule R N p r).mkQ (integerPowerKernelMap R p (r + 1) u x) := by
  simp [integerPowerLayerMap]

/-- The original identity acts identically on every native power layer. -/
@[simp] theorem integerPowerLayerMap_id (p : ℤ) (r : ℕ) :
    integerPowerLayerMap R p r (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  rfl

/-- Original coefficient composition retains its actual order on finite power layers. -/
@[simp] theorem integerPowerLayerMap_comp (p : ℤ) (r : ℕ) (u : M →ₗ[R] N) (v : N →ₗ[R] P) :
    integerPowerLayerMap R p r (v.comp u) =
      (integerPowerLayerMap R p r v).comp (integerPowerLayerMap R p r u) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro y
  rfl

end Submodule
