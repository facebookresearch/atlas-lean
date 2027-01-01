/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalGlobal
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the local–global theorem for ternary forms

The reduction theorem, a Kneser neighbour step, a genus certificate, and the local–global theorem
`reps_of_forall_padic`, on the form `x² + y² + z²`.
-/

@[expose] public section

namespace TernaryGenusTest

open Matrix MathlibExt.NumberTheory.TernaryGenus

/-- The form `x² + y² + z²`. -/
def S111 : Sym3 := ⟨1, 0, 0, 1, 0, 1⟩

theorem S111_posDef : S111.PosDef := by decide

theorem S111_det : S111.det = 1 := by decide

/-- The double sum of `qform_apply`, on `x² + y² + z²` over the rational numbers. -/
example (x : Fin 3 → ℚ) :
    qform (castQ S111.toMatrix) x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [qform_apply]
  simp [S111, Sym3.toMatrix, Fin.sum_univ_three]
  ring

/-- A reduced form equivalent to `x² + y² + z²` has first diagonal entry `1`, by Hermite's bound
`27 a³ ≤ 64 d`. -/
example : ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ (Uᵀ * S111.toMatrix * U) 0 0 = 1 := by
  obtain ⟨U, hU, hred⟩ := exists_isReduced S111.isSymm_toMatrix S111_posDef.pos
  refine ⟨U, hU, ?_⟩
  have h1 := hred.pos
  have h2 := hred.cube_le
  rw [S111.det_toMatrix, S111_det] at h2
  generalize (Uᵀ * S111.toMatrix * U) 0 0 = a at h1 h2 ⊢
  by_contra hne
  have h8 : (2 : ℤ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
  omega

/-- A `5`-neighbour of `ℤ³` containing `(3, 4, 0) / 5`, a vector of norm `1`. -/
example : ∃ R R' : Matrix (Fin 3) (Fin 3) ℚ, R * R' = 1 ∧ R.det ^ 2 = 1 ∧
    IsIntMat (((5 : ℕ) : ℚ) ^ 2 • R) ∧ IsIntMat (((5 : ℕ) : ℚ) ^ 2 • R') ∧
    IsIntMat (Rᵀ * castQ (1 : Matrix (Fin 3) (Fin 3) ℤ) * R) ∧
    IsIntVec (R' *ᵥ (((5 : ℕ) : ℚ)⁻¹ • castV ![3, 4, 0])) := by
  refine exists_neighbor_step isSymm_one (by norm_num) (by norm_num) (fun h => ?_) ?_
  · have := h 0
    norm_num at this
  · decide

/-- The reduced forms of determinant `1`: only `x² + y² + z²` itself. -/
def cert111 : GenusCert where
  boundA := 1
  boundF := 1
  targets := [S111]
  entries := [⟨S111, .equiv 0 ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩⟩]

theorem cert111_check : cert111.check S111 S111.det = true := by decide

/-- `x² + y² + z²` represents `3`, obtained from the local–global theorem and the `2`-adic
representation `(1, 1, 1)`. -/
example : ∃ x : Fin 3 → ℤ, qform S111.toMatrix x = 3 := by
  obtain ⟨S', hS', x, hx⟩ := reps_of_forall_padic S111_posDef cert111_check (N := 3)
    (by norm_num) fun p _ _ => ⟨fun _ => ((1 : ℤ) : ℤ_[p]), by
      rw [qform_castP, show qform S111.toMatrix (fun _ => 1) = 3 by rw [Sym3.qform_toMatrix]; decide]⟩
  simp only [cert111, List.mem_singleton] at hS'
  subst hS'
  exact ⟨x, hx⟩

end TernaryGenusTest
