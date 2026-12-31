/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BlockMatrixHomDirectSum
import Mathlib.RingTheory.Finiteness.Basic

/-! # Tests for block matrices of homomorphisms between finite direct sums -/

open scoped DirectSum
open MathlibExt.Algebra.BlockMatrixHomDirectSumWanted

namespace MathlibExtTest.Algebra.BlockMatrixHomDirectSum

private lemma finiteDimensional_ds_rat (n : ℕ) :
    FiniteDimensional ℚ (⨁ _ : Fin n, ℚ) :=
  Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℚ (Fin n) (fun _ => ℚ)).symm

-- Non-trivial 2×2 block matrix action and non-commutative composition over `ℚ`.
example :
    let M : Fin 2 → Type := fun _ => ℚ
    ∃ e : ((⨁ j : Fin 2, M j) →ₗ[ℚ] (⨁ i : Fin 2, M i)) ≃ₗ[ℚ]
        (∀ i j : Fin 2, (M j →ₗ[ℚ] M i)),
      let U : ∀ i j : Fin 2, (M j →ₗ[ℚ] M i) := fun i j =>
        (match i, j with
          | 0, 0 => (2 : ℚ)
          | 0, 1 => (3 : ℚ)
          | 1, 0 => (0 : ℚ)
          | 1, 1 => (5 : ℚ)) • LinearMap.id
      let x : ⨁ j : Fin 2, M j :=
        DirectSum.lof ℚ (Fin 2) M 0 (1 : ℚ) + DirectSum.lof ℚ (Fin 2) M 1 (4 : ℚ)
      DirectSum.component ℚ (Fin 2) M 0 (e.symm U x) = 14 ∧
      DirectSum.component ℚ (Fin 2) M 1 (e.symm U x) = 20 ∧
      e (e.symm U) 0 1 (1 : ℚ) = 3 := by
  let M : Fin 2 → Type := fun _ => ℚ
  have : FiniteDimensional ℚ (⨁ j : Fin 2, M j) := finiteDimensional_ds_rat 2
  obtain ⟨e, _, hact, _, _⟩ :=
    homDirectSumBlockMatrix.{0, 0, 0, 0, 0, 0} (F := ℚ) (A := ℚ) M M
  let U : ∀ i j : Fin 2, (M j →ₗ[ℚ] M i) := fun i j =>
    (match i, j with
      | 0, 0 => (2 : ℚ)
      | 0, 1 => (3 : ℚ)
      | 1, 0 => (0 : ℚ)
      | 1, 1 => (5 : ℚ)) • LinearMap.id
  let x : ⨁ j : Fin 2, M j :=
    DirectSum.lof ℚ (Fin 2) M 0 (1 : ℚ) + DirectSum.lof ℚ (Fin 2) M 1 (4 : ℚ)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [hact]
    dsimp only [M, U, x]
    simp [Fin.sum_univ_two, DirectSum.component.of]
    norm_num
  · rw [hact]
    dsimp only [M, U, x]
    simp [Fin.sum_univ_two, DirectSum.component.of]
    norm_num
  · rw [e.apply_symm_apply]
    simp

-- Non-commutative composition of two `2×2` upper/lower triangular block maps over `ℚ`.
example :
    let L : Fin 2 → Type := fun _ => ℚ
    let u : (⨁ j : Fin 2, L j) →ₗ[ℚ] (⨁ j : Fin 2, L j) :=
      (DirectSum.lof ℚ (Fin 2) L 0).comp (DirectSum.component ℚ (Fin 2) L 1)
    let v : (⨁ j : Fin 2, L j) →ₗ[ℚ] (⨁ j : Fin 2, L j) :=
      (DirectSum.lof ℚ (Fin 2) L 1).comp (DirectSum.component ℚ (Fin 2) L 0)
    (DirectSum.component ℚ (Fin 2) L 1).comp
      ((v.comp u).comp (DirectSum.lof ℚ (Fin 2) L 1)) = LinearMap.id ∧
    (DirectSum.component ℚ (Fin 2) L 0).comp
      ((u.comp v).comp (DirectSum.lof ℚ (Fin 2) L 0)) = LinearMap.id ∧
    (DirectSum.component ℚ (Fin 2) L 0).comp
      ((v.comp u).comp (DirectSum.lof ℚ (Fin 2) L 0)) = 0 := by
  let L : Fin 2 → Type := fun _ => ℚ
  let u : (⨁ j : Fin 2, L j) →ₗ[ℚ] (⨁ j : Fin 2, L j) :=
    (DirectSum.lof ℚ (Fin 2) L 0).comp (DirectSum.component ℚ (Fin 2) L 1)
  let v : (⨁ j : Fin 2, L j) →ₗ[ℚ] (⨁ j : Fin 2, L j) :=
    (DirectSum.lof ℚ (Fin 2) L 1).comp (DirectSum.component ℚ (Fin 2) L 0)
  have : FiniteDimensional ℚ (⨁ j : Fin 2, L j) := finiteDimensional_ds_rat 2
  obtain ⟨_, _, _, hcomp, _⟩ :=
    homDirectSumBlockMatrix.{0, 0, 0, 0, 0, 0} (F := ℚ) (A := ℚ) L L
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp 2 L u v 1 1]
    ext
    simp [u, v, Fin.sum_univ_two, DirectSum.component.of]
  · rw [hcomp 2 L v u 0 0]
    ext
    simp [u, v, Fin.sum_univ_two, DirectSum.component.of]
  · rw [hcomp 2 L u v 0 0]
    ext
    simp [u, v, Fin.sum_univ_two, DirectSum.component.of]

-- Non-commutative algebra equivalence `End_ℚ(ℚ^{⊕ 2}) ≃ₐ[ℚ] M₂(End_ℚ ℚ)`.
example :
    Nonempty (Module.End ℚ (⨁ _ : Fin 2, ℚ) ≃ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) (Module.End ℚ ℚ)) := by
  have : FiniteDimensional ℚ (⨁ _ : Fin 0, ℚ) := finiteDimensional_ds_rat 0
  obtain ⟨_, _, _, _, hend⟩ :=
    homDirectSumBlockMatrix.{0, 0, 0, 0, 0, 0} (F := ℚ) (A := ℚ)
      (fun _ : Fin 0 => ℚ) (fun _ : Fin 0 => ℚ)
  exact hend 2 ℚ

-- Degenerate boundary `n = 0, m = 2`: source is zero and `e` maps to the empty column tuple.
example :
    ∃ e : ((⨁ j : Fin 0, (fun _ : Fin 0 => ℚ) j) →ₗ[ℚ]
        (⨁ i : Fin 2, (fun _ : Fin 2 => ℚ) i))
        ≃ₗ[ℚ] (∀ _ : Fin 2, ∀ _ : Fin 0, ℚ →ₗ[ℚ] ℚ),
      ∀ U x i, DirectSum.component ℚ (Fin 2) (fun _ : Fin 2 => ℚ) i (e.symm U x) = 0 := by
  have : FiniteDimensional ℚ (⨁ _ : Fin 0, ℚ) := finiteDimensional_ds_rat 0
  have : FiniteDimensional ℚ (⨁ _ : Fin 2, ℚ) := finiteDimensional_ds_rat 2
  obtain ⟨e, _, hact, _, _⟩ :=
    homDirectSumBlockMatrix.{0, 0, 0, 0, 0, 0} (F := ℚ) (A := ℚ)
      (fun _ : Fin 0 => ℚ) (fun _ : Fin 2 => ℚ)
  refine ⟨e, fun U x i => ?_⟩
  rw [hact]
  simp

end MathlibExtTest.Algebra.BlockMatrixHomDirectSum
