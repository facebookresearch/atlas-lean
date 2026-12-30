/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.GlobalNorm

/-!
# Tests for global norms

A vector of `V` is integral at all but finitely many primes, which is what the common module `A`
gives; changing the real norm does not change the subgroup `Λ(V)`; and on the zero space every norm
is zero.
-/

namespace MathlibExt.AlgebraicGeometry.GlobalNorm.Tests

open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

private theorem padic_zero (ν : GlobalNorm V) (p : ℕ) [Fact p.Prime] : ν.padic p 0 = 0 :=
  letI : Norm (ℚ_[p] ⊗[ℚ] V) := ⟨ν.padic p⟩
  ((ν.padic_isNorm p).norm_eq_zero_iff 0).2 rfl

private theorem padic_smul (ν : GlobalNorm V) (p : ℕ) [Fact p.Prime] (c : ℚ_[p])
    (x : ℚ_[p] ⊗[ℚ] V) : ν.padic p (c • x) = ‖c‖ * ν.padic p x :=
  letI : Norm (ℚ_[p] ⊗[ℚ] V) := ⟨ν.padic p⟩
  (ν.padic_isNorm p).norm_smul c x

private theorem padic_nonneg (ν : GlobalNorm V) (p : ℕ) [Fact p.Prime] (x : ℚ_[p] ⊗[ℚ] V) :
    0 ≤ ν.padic p x :=
  letI : Norm (ℚ_[p] ⊗[ℚ] V) := ⟨ν.padic p⟩
  (ν.padic_isNorm p).norm_nonneg x

/-- A vector of `V` has norm at most `1` at every prime not dividing a suitable integer. -/
theorem exists_forall_padic_le_one (ν : GlobalNorm V) (x : V) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M → ν.padic p (1 ⊗ₜ x) ≤ 1 := by
  obtain ⟨N, hN, A, hA, n, b, h⟩ := ν.exists_module
  have hx : x ∈ Submodule.span ℚ (A : Set V) := hA ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha =>
    exact ⟨N, hN, fun p _ hp => ((h p hp).1 _).2 (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  | zero => exact ⟨1, one_pos, fun p _ _ => by simp [padic_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨M₁, h₁, hy⟩ := hy
    obtain ⟨M₂, h₂, hz⟩ := hz
    refine ⟨M₁ * M₂, Nat.mul_pos h₁ h₂, fun p _ hp => ?_⟩
    rw [TensorProduct.tmul_add]
    exact (ν.padic_add_le_max p _ _).trans
      (max_le (hy p fun h => hp (h.mul_right _)) (hz p fun h => hp (h.mul_left _)))
  | smul q y _ hy =>
    obtain ⟨M, hM, hy⟩ := hy
    refine ⟨q.den * M, Nat.mul_pos q.pos hM, fun p _ hp => ?_⟩
    have hq : ‖(q : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one fun h => hp (h.mul_right _)
    have : (1 : ℚ_[p]) ⊗ₜ[ℚ] (q • y) = (q : ℚ_[p]) • ((1 : ℚ_[p]) ⊗ₜ[ℚ] y) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
      rfl
    rw [this, padic_smul]
    exact (mul_le_mul hq (hy p fun h => hp (h.mul_left _)) (padic_nonneg ν p _)
      zero_le_one).trans_eq (one_mul 1)

/-- The real norm can be doubled without changing `Λ(V)`. -/
example (ν : GlobalNorm V) :
    ∃ ν' : GlobalNorm V, (∀ x, ν'.real x = 2 * ν.real x) ∧ ν'.lattice = ν.lattice := by
  obtain ⟨⟨h₀, h₁, h₂⟩, h₃⟩ := ν.real_isNorm
  exact ⟨{ ν with
    real := fun x => 2 * ν.real x
    real_isNorm :=
      letI : Norm (ℝ ⊗[ℚ] V) := ⟨fun x => 2 * ν.real x⟩
      { norm_nonneg := fun x => mul_nonneg zero_le_two (h₀ x)
        norm_smul := fun c x => (congrArg (2 * ·) (h₁ c x)).trans (mul_left_comm _ _ _)
        norm_triangle := fun x y =>
          (mul_le_mul_of_nonneg_left (h₂ x y) zero_le_two).trans_eq (mul_add _ _ _)
        norm_eq_zero_iff := fun x => (mul_eq_zero_iff_left two_ne_zero).trans (h₃ x) } },
    fun _ => rfl, rfl⟩

/-- The zero space has a global norm, and its norms vanish. -/
example : ∃ ν : GlobalNorm (Fin 0 → ℚ), ∀ (p : ℕ) [Fact p.Prime] x, ν.padic p x = 0 := by
  obtain ⟨ν⟩ := GlobalNorm.nonempty (Fin 0 → ℚ)
  exact ⟨ν, fun p _ x => by rw [Subsingleton.elim x 0, padic_zero]⟩

/-- A vector of `Λ(V)` gives a vector of its image in the real completion. -/
example (ν : GlobalNorm V) (x : V) (hx : x ∈ ν.lattice) :
    (1 : ℝ) ⊗ₜ[ℚ] x ∈ ν.realLattice :=
  ⟨x, hx, rfl⟩

end MathlibExt.AlgebraicGeometry.GlobalNorm.Tests
