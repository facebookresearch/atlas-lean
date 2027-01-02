/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.NumberTheory.Padics.PadicIntegers
import MathlibExt.RingTheory.CompleteHuberPairOfAdic

/-! The `p`-adic integers give a complete uniform Tate Huber pair with `p` a pseudouniformizer, and
with both the powerbounded and the plus ring equal to `ℤ_p`. -/

open MathlibExt.RingTheory.CompleteHuberPairModels HuberPair

variable (p : ℕ) [Fact p.Prime]

/-- An element of `ℤ_p[1/p]` whose powers have a common denominator lies in `ℤ_p`. -/
private theorem mem_range_of_pow (r : Localization.Away (p : ℤ_[p])) {k : ℕ}
    (hk : ∀ m : ℕ, algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) p ^ k * r ^ m ∈
      (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p]))).range) :
    r ∈ (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p]))).range := by
  let φ := algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p]))
  have hu : IsUnit (φ p) := IsLocalization.Away.algebraMap_isUnit _
  have hφ : Function.Injective φ := IsLocalization.injective (M := Submonoid.powers (p : ℤ_[p])) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors PadicInt.prime_p.ne_zero)
  suffices h : ∀ (n : ℕ) (a : ℤ_[p]), r * φ p ^ n = φ a → r ∈ φ.range by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : ℤ_[p]) r
    exact h n a ha
  intro n
  induction n with
  | zero => intro a ha; exact ⟨a, by rw [← ha, pow_zero, mul_one]⟩
  | succ n ih =>
    intro a ha
    obtain ⟨c, hc⟩ := hk (k + 1)
    have h1 : a ^ (k + 1) = p * (p ^ (n * (k + 1)) * c) := hφ ((hu.pow k).mul_left_cancel (by
      simp only [map_mul, map_pow]
      rw [← ha, hc]
      ring))
    obtain ⟨b, rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow ⟨_, h1⟩
    refine ih b (hu.mul_right_cancel ?_)
    rw [mul_assoc, ← pow_succ, ha, map_mul, mul_comm]

example : ∃ (P : HuberPair) (φ : ℤ_[p] →+* P.ring), Function.Injective φ ∧
    IsPseudouniformizer (φ p) ∧ P.powerbounded = φ.range ∧ P.plus = φ.range := by
  have hp : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hint : IsIntegrallyClosedIn (⊤ : Subring ℤ_[p]) ℤ_[p] :=
    isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩
  obtain ⟨P, φ, h₁, h₂, h₃, h₄⟩ := HuberPair.exists_of_isAdicComplete
    (fun a ha => (mul_eq_zero.mp ha).resolve_left PadicInt.prime_p.ne_zero)
    (fun r ⟨_, hk⟩ => mem_range_of_pow p r hk) ⊤ (fun _ => trivial) hint
  refine ⟨P, φ, h₁, h₂, Subring.ext h₃, Subring.ext fun r => ⟨fun hr => ?_, ?_⟩⟩
  · exact (h₃ r).mp (P.plus_bound hr)
  · rintro ⟨a, rfl⟩
    exact (h₄ a).mpr trivial
