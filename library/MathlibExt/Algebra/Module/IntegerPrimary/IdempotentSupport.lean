/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Powers

/-!
# Native primary support from an actual idempotent scalar law

An actual polynomial law on the original scalar operator controls every positive
power of that operator. Consequently its native primary component is its original
kernel. Positive-power invariance extends this to an idempotent original power,
without a field, a torsion bound, or a supplied kernel-stability conclusion.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The actual scalar idempotence law controls all its positive original powers. -/
theorem integerScalar_idempotent_power (p : ℤ)
    (h : (p • (LinearMap.id : M →ₗ[R] M)).comp (p • LinearMap.id) = p • LinearMap.id)
    (r : ℕ) (x : M) : p ^ (r + 1) • x = p • x := by
  have hx : p • (p • x) = p • x := LinearMap.congr_fun h x
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      p ^ (r + 1 + 1) • x = p • (p ^ (r + 1) • x) := by rw [pow_succ', mul_smul]
      _ = p • (p • x) := by rw [ih]
      _ = p • x := hx

/-- Native primary support equals the original kernel under the actual scalar idempotence law. -/
theorem integerPrimaryOverRing_eq_kernel_of_idempotent (p : ℤ)
    (h : (p • (LinearMap.id : M →ₗ[R] M)).comp (p • LinearMap.id) = p • LinearMap.id) :
    integerPrimaryOverRing R M p = (p • (LinearMap.id : M →ₗ[R] M)).ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
    cases r with
    | zero => simpa only [pow_zero, one_zsmul, smul_zero] using congrArg (fun x : M => p • x) hr
    | succ r =>
      change p • x = 0
      rwa [integerScalar_idempotent_power R M p h r x] at hr
  · intro x hx
    exact (integerPrimaryOverRing_mem_iff R M p x).2 ⟨1, by simpa using hx⟩

/-- An actual positive-power idempotence law gives the original finite primary kernel. -/
theorem integerPrimaryOverRing_eq_power_kernel (p : ℤ) (r : ℕ) (hr : 0 < r)
    (h : (p ^ r • (LinearMap.id : M →ₗ[R] M)).comp (p ^ r • LinearMap.id) =
      p ^ r • LinearMap.id) :
    integerPrimaryOverRing R M p = (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker := by
  rw [← integerPrimaryOverRing_pow R M p r hr]
  exact integerPrimaryOverRing_eq_kernel_of_idempotent R M (p ^ r) h

/-- The original idempotent-power kernel chart retains every native primary representative. -/
def integerPrimaryIdempotentPowerEquiv (p : ℤ) (r : ℕ) (hr : 0 < r)
    (h : (p ^ r • (LinearMap.id : M →ₗ[R] M)).comp (p ^ r • LinearMap.id) =
      p ^ r • LinearMap.id) :
    integerPrimaryOverRing R M p ≃ₗ[R] (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker :=
  LinearEquiv.ofEq _ _ (integerPrimaryOverRing_eq_power_kernel R M p r hr h)

/-- The idempotent-power chart preserves the original module element. -/
@[simp] theorem integerPrimaryIdempotentPowerEquiv_apply (p : ℤ) (r : ℕ) (hr : 0 < r)
    (h : (p ^ r • (LinearMap.id : M →ₗ[R] M)).comp (p ^ r • LinearMap.id) =
      p ^ r • LinearMap.id) (x : integerPrimaryOverRing R M p) :
    (integerPrimaryIdempotentPowerEquiv R M p r hr h x : M) = x := rfl

end Submodule
