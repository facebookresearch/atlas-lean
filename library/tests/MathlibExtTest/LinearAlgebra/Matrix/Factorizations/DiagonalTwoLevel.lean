/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Factorizations.DiagonalTwoLevel

/-! # Tests for the diagonal two-level factorization -/

open Matrix

namespace MathlibExtTest.DiagonalTwoLevel

-- In zero dimensions the list itself is empty, and its product is the given diagonal.
private lemma emptyProduct (u : Fin 0 → ℂ) :
    (List.ofFn fun t : Fin 0 => diagonalPairFactor u t.val) = [] ∧
      ([] : List (Matrix (Fin 0) (Fin 0) ℂ)).prod = diagonal u :=
  ⟨rfl, prod_diagonalPairFactor (k := 0) u⟩

-- In dimension two there is only one factor and neither phase is discarded.
private lemma singlePair (u : Fin 2 → ℂ) : diagonalPairFactor u 0 = diagonal u := by
  simpa [List.ofFn_succ] using prod_diagonalPairFactor (k := 1) u

-- Identity blocks occupy their designated slots; they are not dropped from the list.
private lemma identitySlots :
    (List.ofFn fun t : Fin 2 => diagonalPairFactor (fun _ : Fin 4 => 1) t.val) = [1, 1] := by
  have h (t : ℕ) : diagonalPairFactor (fun _ : Fin 4 => 1) t = 1 := by
    simp [diagonalPairFactor]
  simp [List.ofFn_succ, h]

private def phases : Fin 4 → ℂ := ![Complex.I, 1, -1, 1]

private lemma phases_norm (i : Fin 4) : ‖phases i‖ = 1 := by
  fin_cases i <;> simp [phases]

-- Check both slots, the untouched coordinate in a selected block, and an off-diagonal entry.
private lemma phaseEntries :
    diagonalPairFactor phases 0 0 0 = Complex.I ∧ diagonalPairFactor phases 0 2 2 = 1 ∧
    diagonalPairFactor phases 1 2 2 = -1 ∧ diagonalPairFactor phases 1 3 3 = 1 ∧
    diagonalPairFactor phases 0 0 1 = 0 := by
  norm_num [diagonalPairFactor, diagonal_apply, phases]

-- Deleting the second factor loses the phase at coordinate two.
private lemma cannotDropSecond : diagonalPairFactor phases 0 ≠ diagonal phases := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 2) h
  norm_num [diagonalPairFactor, diagonal_apply, phases] at he

-- The first factor cannot instead be assigned to the second pair: its first phase is not `1`.
private lemma wrongPair : ¬ (diagonalPairFactor phases 0).IsTwoLevel 2 3 := by
  intro h
  have he := h.2 0 0 (Or.inl ⟨by decide, by decide⟩)
  have hi := congrArg Complex.im he
  norm_num [diagonalPairFactor, phases] at hi

-- Products of determinant-one blocks cannot equal this diagonal.
private lemma noSpecialUnitaryProduct : (diagonal phases).det = -Complex.I ∧
    ¬ ∃ L : List (Matrix (Fin 4) (Fin 4) ℂ), (∀ M ∈ L, M.det = 1) ∧ L.prod = diagonal phases := by
  have hd : (diagonal phases).det = -Complex.I := by
    simp [det_diagonal, Fin.prod_univ_succ, phases]
  refine ⟨hd, ?_⟩
  rintro ⟨L, hL, hp⟩
  have hone : L.prod.det = 1 := by
    clear hp
    induction L with
    | nil => simp
    | cons M L ih =>
      rw [List.prod_cons, det_mul, hL M (by simp), one_mul]
      exact ih (fun A hA => hL A (by simp [hA]))
  rw [hp, hd] at hone
  have hi := congrArg Complex.im hone
  norm_num at hi

-- The two factors commute and realize this same diagonal without discarding its determinant.
private lemma fourPhaseBlocks :
    diagonalPairFactor phases 0 * diagonalPairFactor phases 1 = diagonal phases ∧
      (diagonalPairFactor phases 0).IsTwoLevel 0 1 ∧
      (diagonalPairFactor phases 1).IsTwoLevel 2 3 ∧
      Commute (diagonalPairFactor phases 0) (diagonalPairFactor phases 1) := by
  obtain ⟨_, hf, hc, hp⟩ := diagonal_twoLevel_factorization (k := 2) phases phases_norm
  exact ⟨by simpa [List.ofFn_succ] using hp, (hf 0).2, (hf 1).2, hc 0 1⟩

-- Apply the qubit theorem to this unitary input and recover its two unitary factors.
private lemma fourPhasePowerCount :
    ∃ L : List (Matrix (Fin 4) (Fin 4) ℂ), L.length = 2 ∧ L.prod = diagonal phases ∧
      ∀ M ∈ L, M ∈ unitaryGroup (Fin 4) ℂ := by
  have hU : diagonal phases ∈ unitaryGroup (Fin 4) ℂ := by
    rw [← fourPhaseBlocks.1]
    exact mul_mem (diagonalPairFactor_mem_unitaryGroup phases_norm 0)
      (diagonalPairFactor_mem_unitaryGroup phases_norm 1)
  obtain ⟨hn, hf, _, hp⟩ := diagonal_twoLevel_factorization_two_pow (n := 2) (by decide) phases hU
  refine ⟨_, hn, hp, fun M hM => ?_⟩
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
  exact (hf t).1

-- The author's form of the theorem counts the same two factors as `2 ^ (n - 1)` with `n = 2`.
private lemma fourPhaseCount :
    (List.ofFn fun t : Fin 2 => diagonalPairFactor phases t.val).length = 2 ^ (2 - 1) :=
  (diagonal_unitary_factorization 2 phases phases_norm).2.2.2.2.2 2 (by decide) rfl

-- Dimension six is even but not a qubit dimension. The first and last slots are disjoint.
private lemma sixPairsDisjoint : Disjoint ({0, 1} : Finset (Fin 6)) {4, 5} :=
  diagonalPairFactor_disjoint (s := (0 : Fin 3)) (t := 2) (by decide)

end MathlibExtTest.DiagonalTwoLevel
