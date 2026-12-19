/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionField.DivisorEuler
import Mathlib.Algebra.Field.ZMod

/-!
# Divisor-weighted Euler product tests

Check the limiting case of zero factors in the innermost divisor count, and convergence
with a prime excluded from the product over the binary field.
-/

open Polynomial UniqueFactorizationMonoid MetaMathlibExt Filter Asymptotics
open scoped Topology

namespace MathlibExtTest.NumberTheory.FunctionField.DivisorEuler

open MetaMathlibExt.monicDirichletConv_bFreeIndicator_moebius

example {F : Type*} [Field F] : (X : F[X]) ∈ divisors (monic_X.pow 2) :=
  mem_divisors.mpr ⟨monic_X, dvd_pow_self _ (by decide)⟩

example {F : Type*} [Field F] [Fintype F] (κ : F[X] → ℕ) :
    primeWeight κ 1 ⟨X, monic_X, irreducible_X⟩ = 1 / (Fintype.card F : ℝ) ^ κ X := by
  simp [primeWeight, Real.rpow_neg (by positivity : (0 : ℝ) ≤ Fintype.card F)]

-- For h = 1 all local binomial coefficients are one, even for nonconstant κ.
example {F : Type*} [Field F] [Fintype F] (κ : F[X] → ℕ)
    (hκ : ∀ p : F[X], p.Monic → Irreducible p → 2 ≤ κ p) {m : F[X]} (hm : m.Monic)
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ =>
      (∑ᶠ r ∈ {r : F[X] | r.Monic ∧ (kappaPow κ r).natDegree ≤ N ∧ IsCoprime r m},
        (moebius r : ℝ) / fqNorm (kappaPow κ r) *
          ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f ∣ kappaPow κ r}, (monicDivisorCount 0 f : ℝ) *
            ∑ᶠ g ∈ {g : F[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g) -
      ∏' p : {p : F[X] // p.Monic ∧ Irreducible p ∧ ¬ p ∣ m},
        (1 - 1 / fqNorm p.val ^ κ p)) =O[atTop]
      fun N : ℕ => (Fintype.card F : ℝ) ^ ((1 / (kappaMin κ : ℝ) + ε - 1) * (N + 1)) := by
  simpa only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, sub_self, mul_zero,
    add_zero, mul_one] using sum_moebius_kappaPow_divisorCount_isBigO κ hκ hm le_rfl hε

private instance twoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩

example :
    Tendsto (fun N : ℕ =>
      (∑ᶠ r ∈ {r : (ZMod 2)[X] | r.Monic ∧ (kappaPow (fun _ => 2) r).natDegree ≤ N ∧
          IsCoprime r X}, (moebius r : ℝ) / fqNorm (kappaPow (fun _ => 2) r) *
          ∑ᶠ f ∈ {f : (ZMod 2)[X] | f.Monic ∧ f ∣ kappaPow (fun _ => 2) r},
            (monicDivisorCount 1 f : ℝ) *
              ∑ᶠ g ∈ {g : (ZMod 2)[X] | g.Monic ∧ g ∣ f}, (moebius g : ℝ) / fqNorm g) -
      ∏' p : {p : (ZMod 2)[X] // p.Monic ∧ Irreducible p ∧ ¬ p ∣ X},
        (1 - 1 / fqNorm p.val ^ 2 * (3 + 1 / fqNorm p.val * (1 - 3)))) atTop (𝓝 0) := by
  let κ : (ZMod 2)[X] → ℕ := fun _ => 2
  have hk : (kappaMin κ : ℝ) = 2 := by
    exact_mod_cast le_antisymm (kappaMin_le κ monic_X irreducible_X)
      (kappaMin_ge_two κ (fun _ _ _ => le_rfl))
  have he := sum_moebius_kappaPow_divisorCount_isBigO κ (fun _ _ _ => le_rfl) monic_X
    (h := 2) (by decide) (ε := 1 / 4) (by norm_num)
  have hlim := he.trans_tendsto (by
    rw [hk, ZMod.card]
    norm_num
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 4 : ℝ)))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    convert h0.mul_const ((2 : ℝ) ^ (-(1 / 4 : ℝ))) using 1
    · funext N
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
      ring_nf
    · simp)
  simpa only [κ, show Nat.choose (2 + 2 - 1) 2 = 3 by decide, Nat.cast_ofNat] using hlim

end MathlibExtTest.NumberTheory.FunctionField.DivisorEuler
