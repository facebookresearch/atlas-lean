/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.AdditiveFoldedDifferences

open Polynomial Cslib.CodingTheory.AdditiveFold

private abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The second standard block starts at 4 and visits 4,5,6. The samples (1,4,2) give
-- weighted differences (5,4), then 3. Unweighted forward differences would give another word.
example : let h : Regular (4 : F) 3 := regular_prime_starts (p := 7) (m := 3) (by decide) 1
    let T := blockEquiv (4 : F) 3 h
    T ![1, 4, 2] = ![1, 5, 3] ∧ T.symm ![1, 5, 3] = ![1, 4, 2] := by
  intro h T
  suffices hf : T ![1, 4, 2] = ![1, 5, 3] from ⟨hf, T.symm_apply_eq.mpr hf.symm⟩
  have expand (m : ℕ) (h : Regular (4 : F) (m + 1)) (v : Fin (m + 1) → F) :=
    (block_recursion 4 m h v v).1
  dsimp only [T]
  rw [expand 2 h]
  erw [expand 1 _, expand 0 _]
  funext i
  fin_cases i <;> decide

-- Starting at zero breaks invertibility already at width two. The polynomials 0 and X
-- give different sample blocks (0,0) and (0,1), but identical operator blocks at zero.
example : ¬ ∃ T : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), ∀ f : F[X],
    T (fun j ↦ f.eval (j.val : F)) = fun t ↦ ((Cslib.CodingTheory.AdditiveFoldedMultiplier.forward F ^ t.val) f).eval 0 := by
  rintro ⟨T, h⟩
  have same : T (fun j ↦ (0 : F[X]).eval (j.val : F)) = T (fun j ↦ (X : F[X]).eval j.val) := by
    rw [h 0, h X]
    funext t
    fin_cases t <;> simp [eval_forward]
  have impossible := congrFun (T.injective same) (1 : Fin 2)
  simp at impossible

-- A zero start is harmless at width one: no weight is inverted.
example : Regular (0 : F) 1 := fun _ h ↦ by omega
