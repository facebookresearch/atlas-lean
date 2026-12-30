/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitiveSumSieve
import Mathlib.Tactic.Ring

/-!
# Twisted counts for primitive element sums

Apply `PrimitiveSum.sieve` to each coordinate of `PrimitiveSum.pair_bound`, retaining both
character twists to estimate the weight lost at a single new prime.
-/

namespace MetaMathlibExt.PrimitivePairs

open PrimitiveSum (pair_bound sieve weight)

variable {F : Type} [Field F] [Fintype F]

open Classical in
/-- Let `F : Type` be a finite field of size `Q` with `2 ≤ √Q`. Suppose each `p ∈ S` is
prime and the character `η p` has order `p`. If no member of `S` divides the order of
either twist, the jointly weighted sum on `x` and `x + x⁻¹` differs by at most
`4 ^ S.card * 2 * √Q` from `Q` for trivial twists and from zero otherwise. -/
public theorem weighted_bound (hq : 2 ≤ Real.sqrt (Fintype.card F)) (η : ℕ → MulChar F ℂ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ orderOf (η p) = p)
    (χ ψ : MulChar F ℂ) (hχ : ∀ p ∈ S, ¬p ∣ orderOf χ) (hψ : ∀ p ∈ S, ¬p ∣ orderOf ψ) :
    ‖(∑ x : F, (weight η S x * weight η S (x + x⁻¹) : ℝ) * (χ x * ψ (x + x⁻¹) : ℂ)) -
      (if χ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0)‖ ≤
        4 ^ S.card * (2 * Real.sqrt (Fintype.card F)) := by
  let f (x : F) := ψ (x + x⁻¹) * (weight η S (x + x⁻¹) : ℂ)
  let M := if ψ = 1 then (Fintype.card F : ℂ) else 0
  have h (ρ : MulChar F ℂ) :
      ‖(∑ x : F, f x * ρ x) - (if ρ = 1 then M else 0)‖ ≤
        2 ^ S.card * (2 * Real.sqrt (Fintype.card F)) := by
    have hb (σ : MulChar F ℂ) :
        ‖(∑ x : F, ρ x * σ (x + x⁻¹)) - (if σ = 1 then
          (if ρ = 1 then (Fintype.card F : ℂ) else 0) else 0)‖ ≤
          2 * Real.sqrt (Fintype.card F) := by
      by_cases hσ : σ = 1 <;> simpa [hσ] using pair_bound hq ρ σ
    have hs := sieve η ρ (fun x => x + x⁻¹) _ _ hb S hS ψ hψ
    simp_rw [mul_comm (f _) (ρ _)]
    by_cases hρ : ρ = 1 <;> simpa [f, M, hρ] using hs
  have hs := sieve η f id _ _ h S hS χ hχ
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  have hm : (if χ = 1 ∧ ψ = 1 then (Fintype.card F : ℂ) else 0) =
      (if χ = 1 then M else 0) := by by_cases hc : χ = 1 <;> simp [hc, M]
  rw [hm]
  convert hs using 4
  simp only [f, id_eq, Complex.ofReal_mul]
  ring

end MetaMathlibExt.PrimitivePairs
