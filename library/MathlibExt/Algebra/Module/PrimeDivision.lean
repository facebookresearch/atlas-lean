/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Recognizing rational vector spaces by unique prime division

The additive group is fixed. Asking for a rational module structure does not allow
replacing its addition. Localization of the identity map supplies the scalar action.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.2, Exercise 40, p. 159, and §3.A, proof of Corollary 3A.7,
  pp. 266–267.
-/

public noncomputable section

open Function
open scoped nonZeroDivisors

namespace PrimeDivision

private theorem all_nat {A : Type*} [AddCommGroup A]
    (h : ∀ p : ℕ, p.Prime → Bijective (fun a : A => p • a)) :
    ∀ n : ℕ, n ≠ 0 → Bijective (fun a : A => n • a) := by
  apply induction_on_primes
  · exact fun hn => (hn rfl).elim
  · intro _; simp only [one_smul]; exact ⟨fun _ _ e => e, fun a => ⟨a, rfl⟩⟩
  · intro p n hp ih hn
    have H := (h p hp).comp (ih (by intro e; simp [e] at hn))
    simpa only [Function.comp_def, mul_smul] using H

/-- **An abelian group admits rational scalars exactly when every prime acts bijectively.**
For an abelian group with its given addition, a rational vector-space structure exists if
and only if for each prime $p$ every element has exactly one preimage under multiplication
by $p$. In particular, divisibility alone does not express the criterion.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 40, p. 159, for the rational vector-space criterion in reduced homology.
This criterion for the given addition on an arbitrary abelian group is derived here. -/
theorem ratModule_iff (A : Type*) [AddCommGroup A] : Nonempty (Module ℚ A) ↔
    ∀ p : ℕ, p.Prime → Bijective (fun a : A => p • a) := by
  constructor
  · rintro ⟨m⟩ p hp
    have hu : IsUnit (p : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
    simpa only [Nat.cast_smul_eq_nsmul] using (hu.smul_bijective (β := A))
  · intro h
    have hb (z : ℤ) (hz : z ≠ 0) : Bijective (fun a : A => z • a) := by
      cases z with
      | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using all_nat h n (by
          rintro rfl; exact hz rfl)
      | negSucc n =>
        have H := (Equiv.neg A).bijective.comp (all_nat h (n + 1) (Nat.succ_ne_zero _))
        simpa only [Function.comp_def, negSucc_zsmul, Equiv.neg_apply] using H
    let : IsLocalizedModule (nonZeroDivisors ℤ) (LinearMap.id : A →ₗ[ℤ] A) := {
      map_units := fun s => (Module.End.isUnit_iff _).mpr
        (hb s.val (nonZeroDivisors.ne_zero s.2))
      surj := fun a => ⟨(a, 1), one_smul _ _⟩
      exists_of_eq := fun e => ⟨1, congrArg _ e⟩ }
    exact ⟨IsLocalizedModule.module (A := ℚ) (nonZeroDivisors ℤ) (LinearMap.id : A →ₗ[ℤ] A)⟩

end PrimeDivision
