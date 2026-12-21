/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HilbertSamuel.Function
import MathlibExt.RingTheory.Length.FiniteColength

/-!
# Hilbert–Samuel functions and quotient lengths

Additivity along the adic filtration identifies the sum of graded lengths with a single
quotient length. We retain the equality in `ℕ∞` before passing to natural numbers.
-/

namespace Ideal

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [IsArtinianRing (R ⧸ I)]

/-- For a finite module `M`, the Hilbert–Samuel sum through degree `n - 1` is the length
of `M / IⁿM`, including at `n = 0` where the sum is empty. -/
public theorem hilbertSamuelFunction_cast_eq_length_quotient
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ) :
    (I.hilbertSamuelFunction M n : ℕ∞) = Module.length R (M ⧸ I ^ n • (⊤ : Submodule R M)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : I ^ (n + 1) • (⊤ : Submodule R M) ≤ I ^ n • (⊤ : Submodule R M) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))
    rw [hilbertSamuelFunction_succ, Nat.cast_add, ih, associatedGradedModuleLengthFunction_cast,
      ← Module.length_eq_of_surjective (S := R) (R := R ⧸ I) Ideal.Quotient.mk_surjective,
      Submodule.length_quotient_eq_add_of_le _ _ h, add_comm]
    apply congrArg (· + Module.length R (M ⧸ I ^ n • (⊤ : Submodule R M)))
    apply LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ ?_)
    ext x
    rw [Submodule.mem_smul_top_iff, Submodule.mem_comap, Submodule.subtype_apply,
      pow_succ', ← Submodule.mul_smul]

/-- For the ring itself, the Hilbert–Samuel function is the natural number length of `R / Iⁿ`. -/
public theorem hilbertSamuelFunction_eq_length_quotient (n : ℕ) :
    I.hilbertSamuelFunction R n = (Module.length R (R ⧸ I ^ n)).toNat := by
  have h := I.hilbertSamuelFunction_cast_eq_length_quotient R n
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← h, ENat.toNat_natCast]

end Ideal
