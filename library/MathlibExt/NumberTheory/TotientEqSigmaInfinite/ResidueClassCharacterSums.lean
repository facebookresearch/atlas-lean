/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Character sums over residue classes modulo a prime
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

private lemma sum_prime_characters (r x : ℕ) (hr : r.Prime) (w : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ r, χ (-1) * ∑ p ∈ x.primesLE, χ p * (w p : ℂ) =
      ((r : ℂ) - 1) * ∑ p ∈ (Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ Nat.ModEq r p (r - 1)), (w p : ℂ) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hmod (p : ℕ) : (-1 : ZMod r) = p ↔ Nat.ModEq r p (r - 1) := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hr.one_lt.le, ZMod.natCast_self,
      Nat.cast_one, zero_sub, eq_comm]
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (show IsUnit (-1 : ZMod r) by simp)
  rw [ZMod.inv_neg_one] at horth
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, horth, hmod, Nat.totient_prime hr, Nat.cast_sub hr.one_lt.le,
    Nat.cast_one, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Nat.primesLE_eq_filter_range, Finset.filter_filter]

private lemma principal_prime_error (r x : ℕ) (hr : r.Prime) (w : ℕ → ℝ) :
    ‖(∑ p ∈ x.primesLE, (1 : DirichletCharacter ℂ r) p * (w p : ℂ)) -
      ∑ p ∈ x.primesLE, (w p : ℂ)‖ ≤ |w r| := by
  have hterm (p : ℕ) (hp : p ∈ x.primesLE) :
      (1 : DirichletCharacter ℂ r) p * (w p : ℂ) - (w p : ℂ) =
        if p = r then -(w p : ℂ) else 0 := by
    have hu : IsUnit (p : ZMod r) ↔ p ≠ r :=
      (ZMod.isUnit_iff_coprime p r).trans (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) hr)
    by_cases h : p = r
    · rw [MulChar.map_nonunit _ (fun u => hu.mp u h), zero_mul, zero_sub, ite_eq_left h]
    · rw [MulChar.one_apply (hu.mpr h), one_mul, sub_self, ite_eq_right h]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' ..]
  split <;> simp

open scoped Classical in
private lemma weightedClass_sub_le (r x : ℕ) (hr : r.Prime) (w : ℕ → ℝ) :
    |(∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq r p (r - 1)), w p) -
        (∑ p ∈ x.primesLE, w p) / ((r : ℝ) - 1)| ≤
      ((r : ℝ) - 1)⁻¹ * ((∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
        ‖∑ p ∈ x.primesLE, χ p * (w p : ℂ)‖) + |w r|) := by
  have hpos : 0 < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hr.one_lt)
  rw [le_inv_mul_iff₀ hpos]
  conv_lhs => lhs; rw [← abs_of_pos hpos]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hpos.ne', ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  let S (χ : DirichletCharacter ℂ r) := χ (-1) * ∑ p ∈ x.primesLE, χ p * (w p : ℂ)
  rw [← sum_prime_characters r x hr w,
    ← Finset.sum_erase_add Finset.univ S (Finset.mem_univ 1), add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    simp [S]
  · have hu : IsUnit (-1 : ZMod r) := by simp
    simpa only [S, MulChar.one_apply hu, one_mul] using principal_prime_error r x hr w

open scoped Classical in
/-- Character expansion of the number of primes `p ≤ x` with `p ≡ -1 (mod r)`, for a prime `r`:
its distance to `π(x) / (r - 1)` is at most `(r - 1)⁻¹ (∑_{χ ≠ 1} |∑_{p ≤ x} χ(p)| + 1)`. -/
theorem classCount_sub_le (r x : ℕ) (hr : r.Prime) :
    |(((Finset.range (x + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card : ℝ) -
        (x.primeCounting : ℝ) / ((r : ℝ) - 1)| ≤
      ((r : ℝ) - 1)⁻¹ *
        ((∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, χ p‖) + 1) := by
  simpa only [← Nat.primesLE_eq_filter_range, Finset.sum_const, nsmul_eq_mul, mul_one,
    Complex.ofReal_one, abs_one, Nat.primesLE_card_eq_primeCounting]
    using weightedClass_sub_le r x hr (fun _ => 1)

open scoped Classical in
/-- Character expansion of `θ(x; r, -1) = ∑_{p ≤ x, p ≡ -1 (mod r)} log p` for a prime `r`:
`|θ(x; r, -1) - θ(x) / (r - 1)| ≤ (r - 1)⁻¹ (∑_{χ ≠ 1} |∑_{p ≤ x} χ(p) log p| + log r)`. -/
theorem thetaClass_sub_le (r x : ℕ) (hr : r.Prime) :
    |∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq r p (r - 1)), Real.log p -
        (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log p) / ((r : ℝ) - 1)| ≤
      ((r : ℝ) - 1)⁻¹ *
        ((∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, χ p * ((Real.log p : ℝ) : ℂ)‖) +
          Real.log r) := by
  simpa only [← Nat.primesLE_eq_filter_range,
    abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hr.one_lt.le))]
    using weightedClass_sub_le r x hr (fun p => Real.log p)

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
