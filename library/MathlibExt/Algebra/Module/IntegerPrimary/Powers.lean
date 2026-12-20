/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.StageKernels
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Native primary support under original scalar powers and divisibility

Original integer divisibility induces inclusion of the native primary supports.
Every positive power has exactly the original primary support: the finite power
witnesses are cofinal, without any global module bound. Original coefficient
restrictions therefore agree after transport along these submodule equalities.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- Original scalar divisibility gives inclusion of the actual native primary supports. -/
theorem integerPrimaryOverRing_le_of_dvd {p q : ℤ} (h : p ∣ q) :
    integerPrimaryOverRing R M p ≤ integerPrimaryOverRing R M q := by
  obtain ⟨a, rfl⟩ := h
  intro x hx
  obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
  apply (integerPrimaryOverRing_mem_iff R M (p * a) x).2
  refine ⟨r, ?_⟩
  rw [mul_pow, mul_comm (p ^ r) (a ^ r), mul_smul, hr, smul_zero]

/-- Every original positive-power support lies in the original scalar primary support. -/
theorem integerPrimaryOverRing_pow_le (p : ℤ) (r : ℕ) :
    integerPrimaryOverRing R M (p ^ r) ≤ integerPrimaryOverRing R M p := by
  intro x hx
  obtain ⟨s, hs⟩ := (integerPrimaryOverRing_mem_iff R M (p ^ r) x).1 hx
  apply (integerPrimaryOverRing_mem_iff R M p x).2
  exact ⟨r * s, by simpa only [pow_mul] using hs⟩

/-- A positive original exponent retains every element of the original primary support. -/
theorem integerPrimaryOverRing_le_pow (p : ℤ) (r : ℕ) (hr : 0 < r) :
    integerPrimaryOverRing R M p ≤ integerPrimaryOverRing R M (p ^ r) := by
  intro x hx
  obtain ⟨s, hs⟩ := (integerPrimaryOverRing_mem_iff R M p x).1 hx
  have hn : s ≤ r * s := by
    calc
      s = s * 1 := (Nat.mul_one s).symm
      _ ≤ s * r := Nat.mul_le_mul_left s hr
      _ = r * s := Nat.mul_comm _ _
  obtain ⟨a, ha⟩ := pow_dvd_pow p hn
  apply (integerPrimaryOverRing_mem_iff R M (p ^ r) x).2
  refine ⟨s, ?_⟩
  rw [← pow_mul, ha, mul_comm (p ^ s) a, mul_smul, hs, smul_zero]

/-- Every positive original power has exactly the original native primary support. -/
theorem integerPrimaryOverRing_pow (p : ℤ) (r : ℕ) (hr : 0 < r) :
    integerPrimaryOverRing R M (p ^ r) = integerPrimaryOverRing R M p :=
  le_antisymm (integerPrimaryOverRing_pow_le R M p r)
    (integerPrimaryOverRing_le_pow R M p r hr)

/-- The native equality chart between a positive power support and the original support. -/
def integerPrimaryPowerEquiv (p : ℤ) (r : ℕ) (hr : 0 < r) :
    integerPrimaryOverRing R M (p ^ r) ≃ₗ[R] integerPrimaryOverRing R M p :=
  LinearEquiv.ofEq _ _ (integerPrimaryOverRing_pow R M p r hr)

/-- The equality chart retains the original module representative. -/
@[simp] theorem integerPrimaryPowerEquiv_apply (p : ℤ) (r : ℕ) (hr : 0 < r)
    (x : integerPrimaryOverRing R M (p ^ r)) :
    (integerPrimaryPowerEquiv R M p r hr x : M) = x := rfl

end Submodule
