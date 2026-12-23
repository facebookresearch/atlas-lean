/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.FreeGroup.Reduce
import MathlibExt.GroupTheory.FreeGroup.SquareEmbedding

/-! # Tests for the free square in the automorphism group of a free group -/

open FreeGroup (of of_ne_one exists_square_embedding_mulAut)

local notation "F₃" => FreeGroup (Option Bool)
local notation "F₂" => Subgroup.closure (Set.range fun i : Bool => of (some i))
local notation "q" => (of (none : Option Bool))
local notation "a" => of (some false)
local notation "b" => of (some true)

-- Even a diagonal pair acts nontrivially, although deleting q from its image gives 1.
example : ∃ σ : MulAut F₃, σ ≠ 1 ∧ σ a = a ∧ σ b = b ∧ σ q = a⁻¹ * q * a := by
  obtain ⟨φ, hinj, h, _⟩ := exists_square_embedding_mulAut
  let u : F₂ := ⟨a, Subgroup.subset_closure ⟨false, rfl⟩⟩
  obtain ⟨hfix, hq⟩ := h (u, u)
  refine ⟨φ (u, u), ?_, hfix false, hfix true, hq⟩
  intro he
  have hu := hinj (he.trans (map_one φ).symm)
  exact of_ne_one (some false) (congrArg (fun p : F₂ × F₂ => (p.1 : F₃)) hu)

-- Composition reverses the order of the letters on the left of q, but not on the right.
example : ∃ σ τ : MulAut F₃, σ q = a⁻¹ * q * b ∧ τ q = b⁻¹ * q * a ∧
    (σ * τ) q = b⁻¹ * a⁻¹ * q * (b * a) := by
  obtain ⟨φ, _, h, _⟩ := exists_square_embedding_mulAut
  let u : F₂ := ⟨a, Subgroup.subset_closure ⟨false, rfl⟩⟩
  let v : F₂ := ⟨b, Subgroup.subset_closure ⟨true, rfl⟩⟩
  refine ⟨φ (u, v), φ (v, u), (h _).2, (h _).2, ?_⟩
  rw [← map_mul, (h _).2]
  simp [u, v]
