/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SimultaneousHermitianGenerators
import Mathlib.Tactic.FinCases

namespace Matrix.GeneratingPartnerTests

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev D : M := single 0 0 1
private abbrev N : M := single 0 1 1
private abbrev F : M := single 1 0 1
private noncomputable abbrev H : M := N + F
private noncomputable abbrev A : M := (2 : ℂ) • (1 : M) + N
private abbrev gen (X Y : M) := Algebra.adjoin ℂ ({X, Y} : Set M)

private theorem full (U : Subalgebra ℂ M) (hn : N ∈ U) (hf : F ∈ U) : U = ⊤ := by
  have hd : D ∈ U := by simpa [N, F, D] using U.mul_mem hn hf
  have he : single 1 1 (1 : ℂ) ∈ U := by simpa [F, N] using U.mul_mem hf hn
  have hunit (i j : Fin 2) : single i j (1 : ℂ) ∈ U := by
    fin_cases i <;> fin_cases j <;> first | exact hd | exact he | exact hn | exact hf
  apply top_unique; intro X _; rw [matrix_eq_sum_single X]
  apply sum_mem; intro i _; apply sum_mem; intro j _
  simpa only [smul_single, smul_eq_mul, mul_one] using SMulMemClass.smul_mem (X i j) (hunit i j)

-- D = diag(1,0). Left and right multiplication by D separate the two entries of H.
private theorem diagonal_pair : gen D H = ⊤ := by
  let U := gen D H
  have hd : D ∈ U := Algebra.subset_adjoin (Set.mem_insert ..)
  have hh : H ∈ U := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  apply full
  · simpa [H, D, N, F, mul_add, single_mul_single_of_ne] using U.mul_mem hd hh
  · simpa [H, D, N, F, add_mul, single_mul_single_of_ne] using U.mul_mem hh hd

-- For 2I+E₀₁ use the non-Hermitian offset E₀₁: the same H still works.
private theorem jordan_pair : gen A (H + N) = ⊤ := by
  let U := gen A (H + N)
  have ha : A ∈ U := Algebra.subset_adjoin (Set.mem_insert ..)
  have hh : H + N ∈ U := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hc : (2 : ℂ) • (1 : M) ∈ U := SMulMemClass.smul_mem 2 (U.one_mem)
  have hn : N ∈ U := by simpa [A] using U.sub_mem ha hc
  have hH : H ∈ U := by simpa using U.sub_mem hh hn
  exact full U hn (by simpa [H] using U.sub_mem hH hn)

example : H.IsHermitian ∧ gen D (H + 0) = ⊤ ∧ gen A (H + N) = ⊤ := by
  refine ⟨?_, by simpa using diagonal_pair, jordan_pair⟩
  change (N + F)ᴴ = _; simp [N, F, H, add_comm]

-- The theorem works with arbitrary complex offsets, not just Hermitian ones.
example (C : Bool → M) : ∃ X : M, X.IsHermitian ∧ gen D (X + C false) = ⊤ ∧
    gen A (X + C true) = ⊤ := by
  let P (j : Bool) : M := if j then A else D
  have hns (j : Bool) (z : ℂ) : P j ≠ z • 1 := by
    intro h; cases j
    · have e := congrArg (fun Y : M => Y 0 0) h; have f := congrArg (fun Y : M => Y 1 1) h
      simp [P, D] at e f; grind
    · have e := congrArg (fun Y : M => Y 0 1) h; simp [P, A, N] at e
  obtain ⟨X, hX, h⟩ := exists_simultaneous_isHermitian_generating_partner P C hns
  exact ⟨X, hX, h false, h true⟩

end Matrix.GeneratingPartnerTests
