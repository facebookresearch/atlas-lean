/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Physics.LatticeHamiltonianGap
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for gapped and gapless matrix families -/

open WantedExt.Physics.LatticeHamiltonian

namespace MathlibExtTest.Physics.LatticeHamiltonianGap

private lemma levels_diagonal {n : ℕ} (v : Fin n → ℝ) (hv : Monotone v) :
    energyLevels (Matrix.diagonal (fun i ↦ (v i : ℂ))) = List.ofFn v := by
  let D := (Finset.univ : Finset (Fin n)).val.map fun i ↦ (v i : ℂ)
  have hr : (Matrix.diagonal (fun i ↦ (v i : ℂ))).charpoly.roots = D := by
    rw [Matrix.charpoly_diagonal, ← Polynomial.roots_multiset_prod_X_sub_C D]
    simp [D, Finset.prod, Function.comp_def]
  rw [energyLevels, hr]
  unfold D
  rw [Multiset.map_map]
  simp only [Function.comp_def, Complex.ofReal_re, Fin.univ_val_map, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hv.sortedLE_ofFn.pairwise

-- The first system is degenerate. Thereafter the exact lower bound is attained.
example : HasSpectralGapAtLeast (fun L ↦ if L = 0 then 0 else
    Matrix.diagonal (fun i : Fin 2 ↦ ((i.val : ℝ) : ℂ))) 1 := by
  refine ⟨one_pos, 0, fun L hL ↦ ?_⟩
  simp only [ite_eq_right hL.ne']
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr (by simp [IsSelfAdjoint]), ?_⟩
  have hm : Monotone (fun i : Fin 2 ↦ (i.val : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr h
  simp only [spectralGap, groundEnergy, levels_diagonal _ hm]
  norm_num [List.ofFn_succ, List.count_cons]

-- A missing second level must not give a spurious gap of one above energy −1.
example : ¬ IsGapped (fun _ ↦ Matrix.diagonal (fun _ : Fin 1 ↦ ((-1 : ℝ) : ℂ))) := by
  rintro ⟨γ, _, N, hN⟩
  have hlen := (hN (N + 1) (Nat.lt_succ_self N)).2.1
  rw [levels_diagonal _ monotone_const, List.length_ofFn] at hlen
  exact Nat.not_succ_le_self 1 hlen

-- With no interactions on a chain of two-level sites, increasing the number of
-- configurations does not create new spectral values.
example :
    ¬ IsGapped (fun L ↦ (0 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)) ∧
    ¬ IsGapless (fun L ↦ (0 : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ)) :=
  zero_neither_gapped_nor_gapless (fun L ↦ Fin L → Fin 2)

-- The mesh 0, 0, 1/(L+1), …, 1 fills [0,1] even with a repeated ground level.
example : IsGapless (fun L ↦ Matrix.diagonal (fun i : Fin (L + 3) ↦
    Complex.ofReal (((i.val - 1 : ℕ) : ℝ) / (L + 1)))) := by
  refine ⟨1, one_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  refine ⟨N, fun L hL ↦ ?_⟩
  let v : Fin (L + 3) → ℝ := fun i ↦ ((i.val - 1 : ℕ) : ℝ) / (L + 1)
  have hd : 0 < (L : ℝ) + 1 := by positivity
  have hm : Monotone v := fun _ _ h ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le_sub_right h 1)) hd.le
  have hA : (Matrix.diagonal (fun i ↦ (v i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr (by simp [IsSelfAdjoint])
  dsimp only
  refine ⟨hA, ?_, ?_⟩
  · rw [levels_diagonal v hm, List.length_ofFn]
    omega
  · have hg : groundEnergy (Matrix.diagonal (fun i ↦ (v i : ℂ))) = 0 := by
      rw [groundEnergy, levels_diagonal v hm, List.ofFn_succ, List.getD_cons_zero]
      simp [v]
    rw [hg, zero_add]
    intro x hx
    have hb : ⌊x * (L + 1)⌋₊ ≤ L + 1 := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_left hd.le hx.2)
    let i : Fin (L + 3) := ⟨⌊x * (L + 1)⌋₊ + 1, by omega⟩
    refine ⟨v i, ?_, ?_⟩
    · rw [← mem_energyLevels_iff_mem_spectrum hA, levels_diagonal v hm]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · apply edist_le_coe.mpr
      apply dist_le_coe.mp
      have heq (y : ℝ) : x - y / (L + 1) = (x * (L + 1) - y) / (L + 1) := by
        rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
      rw [Real.dist_eq, show v i = (⌊x * (L + 1)⌋₊ : ℝ) / (L + 1) by simp [v, i],
        heq, abs_div, abs_of_pos hd]
      have hNL : (N : ℝ) + 1 ≤ L + 1 := by exact_mod_cast Nat.add_le_add_right hL.le 1
      exact (div_le_div_of_nonneg_right (Nat.abs_sub_floor_le (mul_nonneg hx.1 hd.le)) hd.le).trans
        ((one_div_le_one_div_of_le (by positivity) hNL).trans hN.le)

end MathlibExtTest.Physics.LatticeHamiltonianGap
