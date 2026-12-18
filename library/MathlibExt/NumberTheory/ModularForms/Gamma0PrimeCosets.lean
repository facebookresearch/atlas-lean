/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp

/-!
# Right cosets of `Γ₀(p)` for a prime `p`

`CongruenceSubgroup.existsUnique_mul_inv_mem_Gamma0_prime`: for a prime `p`, the `p + 1`
matrices `1` and `S Tᵏ` (`0 ≤ k < p`) represent the right cosets of `Γ₀(p)` in `SL(2, ℤ)`: every
`γ` lies in exactly one of `Γ₀(p)` and `Γ₀(p) S Tᵏ`.

The lower-left entry of `γ (S Tᵏ)⁻¹` is `c k - d` for `γ = !![a, b; c, d]`, so `γ ∈ Γ₀(p) S Tᵏ`
exactly when `c k ≡ d (mod p)`. If `p ∤ c` this has exactly one solution `k` modulo `p`, and
`γ ∉ Γ₀(p)`; if `p ∣ c`, then `γ ∈ Γ₀(p)`, and `c k ≡ d` would give `p ∣ d`, against
`a d - b c = 1`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19,
  Lemma 19.16 and its proof, pp. 7–8.
-/

@[expose] public section

open Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- **Right cosets of `Γ₀(p)` for a prime `p`.** Let `p` be a prime. The `p + 1` matrices `1`
and `S Tᵏ`, for `k ∈ ZMod p` (that is, `0 ≤ k < p`, through `ZMod.val`), represent the right
cosets of `Γ₀(p)` in `SL(2, ℤ)`: for every `γ ∈ SL(2, ℤ)` there is exactly one index
`i : Option (ZMod p)` with `γ rᵢ⁻¹ ∈ Γ₀(p)`, where `r_none = 1` and `r_(some k) = S T^k`. -/
theorem existsUnique_mul_inv_mem_Gamma0_prime (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    ∃! (i : Option (ZMod p)), γ * (i.elim 1 fun k => S * T ^ (k.val : ℤ))⁻¹ ∈ Gamma0 p := by
  have key : ∀ k : ZMod p, γ * (S * T ^ (k.val : ℤ))⁻¹ ∈ Gamma0 p ↔
      ((γ 1 0 : ℤ) : ZMod p) * k = ((γ 1 1 : ℤ) : ZMod p) := by
    intro k
    rw [Gamma0_mem, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, ModularGroup.coe_S]
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ← sub_eq_add_neg,
      sub_eq_zero]
  have h1 : γ * (1 : SL(2, ℤ))⁻¹ ∈ Gamma0 p ↔ ((γ 1 0 : ℤ) : ZMod p) = 0 := by
    rw [inv_one, mul_one, Gamma0_mem]
  have hdet : ((γ 0 0 : ℤ) : ZMod p) * ((γ 1 1 : ℤ) : ZMod p) -
      ((γ 0 1 : ℤ) : ZMod p) * ((γ 1 0 : ℤ) : ZMod p) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod p))
      (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ))
    simp only [Matrix.SpecialLinearGroup.det_coe, Int.cast_one, Int.cast_sub,
      Int.cast_mul] at this
    exact this.symm
  by_cases hc : ((γ 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨none, h1.2 hc, ?_⟩
    rintro (_ | k) hk
    · rfl
    · exfalso
      have := (key k).1 hk
      rw [hc, zero_mul] at this
      rw [hc, ← this] at hdet
      simp at hdet
  · refine ⟨some (((γ 1 1 : ℤ) : ZMod p) / ((γ 1 0 : ℤ) : ZMod p)), (key _).2 ?_, ?_⟩
    · field_simp
    rintro (_ | k) hk
    · exact absurd (h1.1 hk) hc
    · have := (key k).1 hk
      simp only [Option.some.injEq]
      field_simp
      rw [← this]
      ring

end CongruenceSubgroup
