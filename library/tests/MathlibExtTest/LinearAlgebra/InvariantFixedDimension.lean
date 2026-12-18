/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.InvariantFixedDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

open Module Submodule

private abbrev F := ZMod 2
private abbrev V := Fin 3 → F

-- A cyclic permutation moves the first coordinate vector off its line, even over F₂.
private def cycle : End F V where
  toFun x := ![x 2, x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

private lemma nonscalar : ¬ ∃ a : F, cycle = a • 1 := by
  rintro ⟨a, h⟩
  have he := congrArg (fun T : End F V => T ![1, 0, 0] 1) h
  change (1 : F) = a * 0 at he
  exact one_ne_zero (he.trans (mul_zero a))

-- With k=2 this is a plane, not just the non-invariant line detected above.
example : ∃ W : Submodule F V, finrank F W = 2 ∧ ∃ v ∈ W, cycle v ∉ W := by
  by_contra! h
  apply nonscalar
  apply cycle.exists_eq_smul_one_of_invariant_fixed_finrank (k := 2) (by decide)
    (by rw [finrank_fin_fun]; decide)
  exact fun W hw => (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem cycle).mpr (h W hw)

-- Both dimension bounds matter: this same nonscalar map preserves all subspaces at each endpoint.
example : (∀ W : Submodule F V, finrank F W = 0 ∨ finrank F W = 3 → W ∈ cycle.invtSubmodule) ∧
    ¬ ∃ a : F, cycle = a • 1 := by
  refine ⟨?_, nonscalar⟩
  rintro W (h | h)
  · rw [Submodule.finrank_eq_zero.mp h]; simp [Module.End.mem_invtSubmodule]
  · have ht : W = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans (finrank_fin_fun F).symm)
    rw [ht]; simp [Module.End.mem_invtSubmodule]
