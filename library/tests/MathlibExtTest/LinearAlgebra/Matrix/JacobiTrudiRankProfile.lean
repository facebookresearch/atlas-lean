/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JacobiTrudiRankProfile
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace JacobiTrudiRankProfileTest
open Matrix Matrix.JacobiTrudi Polynomial
open scoped Matrix Polynomial

private abbrev rect : Fin 3 → ℕ := fun _ ↦ 2

private noncomputable abbrev J := specialization rect

private lemma sorted : Antitone rect := fun _ _ _ ↦ le_rfl

private abbrev fiber (t : ℚ) := {b : (i : Fin 3) × Fin (rect i) // (b.1.val : ℚ) - b.2.val = t}

private lemma fiberCard (t : ℚ) : Fintype.card (fiber t) =
    (Finset.univ.filter (fun b : (i : Fin 3) × Fin (rect i) ↦ (b.1.val : ℚ) - b.2.val = t)).card :=
  Fintype.card_subtype _

-- At one the entries are all one and two boxes, (1,0) and (2,1), have content -1.
example : J.map (evalRingHom 1) = of (fun _ _ : Fin 3 ↦ (1 : ℚ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [J, specialization, Nat.factorial, ascPochhammer, rect]

example : (J.map (evalRingHom 1)).rank = 1 ∧ rootMultiplicity 1 J.det = 2 := by
  have h := nullity_and_multiplicity rect sorted 1
  have c : Fintype.card (fiber 1) = 2 := by
    rw [fiberCard]
    have two : (Finset.univ.filter (fun b : (i : Fin 3) × Fin (rect i) ↦
        (b.1.val : ℚ) - b.2.val = 1)) = {⟨1, 0⟩, ⟨2, 1⟩} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [two]; decide
  change 3 - (J.map (evalRingHom 1)).rank = Fintype.card (fiber 1) ∧ _ at h
  rw [c] at h; exact ⟨by omega, h.2⟩

-- Off the integer content diagonals the matrix is nonsingular.
example : (J.map (evalRingHom (1 / 2))).rank = 3 ∧ rootMultiplicity (1 / 2) J.det = 0 := by
  have h := nullity_and_multiplicity rect sorted (1 / 2)
  have c : Fintype.card (fiber (1 / 2)) = 0 := by
    rw [fiberCard, Finset.card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num
  change 3 - (J.map (evalRingHom (1 / 2))).rank = Fintype.card (fiber (1 / 2)) ∧ _ at h
  rw [c] at h; have le := (J.map (evalRingHom (1 / 2))).rank_le_width; exact ⟨by omega, h.2⟩

-- A direct polynomial determinant calculation, independent of the rank theorem.

private noncomputable abbrev h (k : ℕ) : ℚ[X] := C ((k.factorial : ℚ)⁻¹) * ascPochhammer ℚ k

private lemma entries : J = !![h 2, h 3, h 4; h 1, h 2, h 3; 1, h 1, h 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [specialization, J, h, rect]

example : (144 : ℚ[X]) * J.det = X ^ 2 * (X + 1) * (X - 1) ^ 2 * (X - 2) := by
  apply Polynomial.funext; intro t; rw [entries, det_fin_three]
  norm_num [h, ascPochhammer, Nat.factorial, eval_comp]
  ring

-- Zero padding is allowed: the entry below the diagonal here has negative index and is zero.
example : specialization (![1, 0] : Fin 2 → ℕ) 1 0 = 0 := by norm_num [specialization]

end JacobiTrudiRankProfileTest
