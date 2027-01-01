/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.PrimePowerEstimate
public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Complete Kloosterman sums for arbitrary moduli

For a positive modulus and an injective complex additive character, split the sum
over a product of coprime factors by the Chinese remainder theorem. The two induced
characters are injective, and the natural coefficients stay fixed throughout the induction.
-/

namespace MetaMathlibExt.Kloosterman

open Finset

private theorem complete_coprime {m n : ℕ} [NeZero m] [NeZero n] (hmn : Nat.Coprime m n)
    (ψ : AddChar (ZMod (m * n)) ℂ) (hψ : Function.Injective ψ) (a b : ℕ) :
    ∃ χ : AddChar (ZMod m) ℂ, ∃ ξ : AddChar (ZMod n) ℂ, Function.Injective χ ∧
      Function.Injective ξ ∧ complete ψ a b = complete χ a b * complete ξ a b := by
  let e := ZMod.chineseRemainder hmn
  let φ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  let χ := φ.compAddMonoidHom (AddMonoidHom.inl (ZMod m) (ZMod n))
  let ξ := φ.compAddMonoidHom (AddMonoidHom.inr (ZMod m) (ZMod n))
  have hi : Function.Injective φ := hψ.comp e.symm.injective
  refine ⟨χ, ξ, (fun _ _ h ↦ congrArg Prod.fst (hi h)),
    (fun _ _ h ↦ congrArg Prod.snd (hi h)), ?_⟩
  have he (t : ZMod (m * n)) : ψ t = χ (e t).1 * ξ (e t).2 := by
    change ψ t = φ ((e t).1, 0) * φ (0, (e t).2)
    rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    exact (congrArg ψ (e.symm_apply_apply t)).symm
  let E := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let F (v : (ZMod m)ˣ × (ZMod n)ˣ) :=
    χ (a * (v.1 : ZMod m) + b * (↑v.1⁻¹ : ZMod m)) *
      ξ (a * (v.2 : ZMod n) + b * (↑v.2⁻¹ : ZMod n))
  calc
    _ = ∑ v, F v := by
      rw [← Equiv.sum_comp E.toEquiv F]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [he, map_add, map_mul, map_mul, map_natCast, map_natCast]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, complete, complete, sum_mul]
      simp only [F, mul_sum]

/-- For an injective complex additive character modulo a positive integer and natural
coefficients `a` and `b`, the complete sum is bounded by the divisor count times the
square root of the modulus times the square root of its gcd with `b`. -/
public theorem norm_complete {n : ℕ} [hnz : NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hψ : Function.Injective ψ) (a b : ℕ) :
    ‖complete ψ a b‖ ≤ n.divisors.card * Real.sqrt n * Real.sqrt (Nat.gcd n b) := by
  induction n using Nat.recOnPrimeCoprime generalizing hnz with
  | zero => exact (NeZero.ne 0 rfl).elim
  | prime_pow p d hp =>
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow]
    exact norm_complete_prime_pow d ψ hψ a b
  | coprime m n hm hn hmn ihm ihn =>
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨χ, ξ, hχ, hξ, he⟩ := complete_coprime hmn ψ hψ a b
    rw [he, norm_mul, hmn.card_divisors_mul, Nat.gcd_comm, hmn.gcd_mul,
      Nat.gcd_comm b m, Nat.gcd_comm b n, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_mul (Nat.cast_nonneg _)]
    refine (mul_le_mul (ihm χ hχ) (ihn ξ hξ) (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)

end MetaMathlibExt.Kloosterman
