/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ProductExpansion

/-! Boundary cases of product-expansion, and rectangular pairs that tell its two weights apart. -/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

-- With a constant `ρ ≤ 0`, every pair is product-expanding.
example {n₁ n₂ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂))
    {ρ : ℝ} (hρ : ρ ≤ 0) : ProductExpanding C₁ C₂ ρ := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨a, ha, b, hb, rfl,
    (mul_nonpos_of_nonpos_of_nonneg hρ (by positivity)).trans (by positivity)⟩

-- With no columns, every constant works.
example {n₁ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin 0)) (ρ : ℝ) :
    ProductExpanding C₁ C₂ ρ := by
  intro x _
  refine ⟨0, zero_mem _, 0, zero_mem _, Subsingleton.elim _ _, ?_⟩
  have h : hammingNorm (fun (_ : Fin 0) (_ : Fin n₁) => (0 : ZMod 2)) = 0 := hammingNorm_zero
  simp [h]

-- Two constants for the two pairs give their minimum for both.
example {n₁ n₂ : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂))
    {ρ₁ ρ₂ : ℝ} (h₁ : ProductExpanding C₁ C₂ ρ₁)
    (h₂ : ProductExpanding (dual C₁) (dual C₂) ρ₂) :
    TwoSidedProductExpanding C₁ C₂ (min ρ₁ ρ₂) :=
  ⟨h₁.mono (min_le_left _ _), h₂.mono (min_le_right _ _)⟩

-- A nonzero column of length `2` costs `2`: for the full code of length `2` and the zero code of
-- length `1`, the constant `1 / 2` works and `1` does not.
example : ProductExpanding (⊤ : LinearCode (ZMod 2) (Fin 2)) (⊥ : LinearCode (ZMod 2) (Fin 1))
    (1 / 2) := by
  intro x _
  refine ⟨x, mem_columnCode.mpr fun _ => trivial, 0, zero_mem _, (add_zero x).symm, ?_⟩
  have h : (hammingNorm (fun j i => x (i, j)) : ℝ) ≤ hammingNorm x := by
    exact_mod_cast (by decide : ∀ x : Fin 2 × Fin 1 → ZMod 2,
      hammingNorm (fun j i => x (i, j)) ≤ hammingNorm x) x
  have h₀ : hammingNorm (fun (i : Fin 2) (j : Fin 1) => (0 : Fin 2 × Fin 1 → ZMod 2) (i, j)) = 0 :=
    by decide
  rw [h₀]
  push_cast
  linarith

example : ¬ ProductExpanding (⊤ : LinearCode (ZMod 2) (Fin 2)) (⊥ : LinearCode (ZMod 2) (Fin 1))
    1 := by
  intro h
  let x : Fin 2 × Fin 1 → ZMod 2 := Pi.single (0, 0) 1
  obtain ⟨a, _, b, hb, hab, hle⟩ :=
    h x (Submodule.mem_sup_left (mem_columnCode.mpr fun _ => trivial))
  have hb₀ : b = 0 := by
    ext ⟨i, j⟩
    exact congrFun ((Submodule.mem_bot _).mp (mem_rowCode.mp hb i)) j
  subst hb₀
  rw [add_zero] at hab
  subst hab
  have h₁ : hammingNorm (fun j i => x (i, j)) = 1 := by decide
  have h₂ : hammingNorm x = 1 := by decide
  rw [h₁, h₂, one_mul] at hle
  have h₃ : (0 : ℝ) ≤ (1 : ℕ) * hammingNorm fun (i : Fin 2) (j : Fin 1) =>
      (0 : Fin 2 × Fin 1 → ZMod 2) (i, j) := by positivity
  push_cast at hle h₃
  linarith

-- With the two lengths exchanged, a nonzero column has length `1` and the constant `1` works.
example : ProductExpanding (⊤ : LinearCode (ZMod 2) (Fin 1)) (⊥ : LinearCode (ZMod 2) (Fin 2))
    1 := by
  intro x _
  refine ⟨x, mem_columnCode.mpr fun _ => trivial, 0, zero_mem _, (add_zero x).symm, ?_⟩
  have h : (hammingNorm (fun j i => x (i, j)) : ℝ) ≤ hammingNorm x := by
    exact_mod_cast (by decide : ∀ x : Fin 1 × Fin 2 → ZMod 2,
      hammingNorm (fun j i => x (i, j)) ≤ hammingNorm x) x
  have h₀ : hammingNorm (fun (i : Fin 1) (j : Fin 2) => (0 : Fin 1 × Fin 2 → ZMod 2) (i, j)) = 0 :=
    by decide
  rw [h₀]
  push_cast
  linarith
