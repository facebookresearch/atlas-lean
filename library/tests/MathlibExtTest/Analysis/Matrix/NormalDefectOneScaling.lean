/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.NormalDefectOneScaling
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# A cyclic completion and an obstructed weighted shift

The two-dimensional shift is the corner of a three-cycle. There is no nonnormal two-by-two
counterexample: scaling an SVD by its largest singular value leaves only one direction to
dilate (Kaliuzhnyi-Verbovetskyi–Spitkovsky–Woerdeman, p. 2). The negative example is thus
three-dimensional and has a rank-three self-commutator.
-/

open scoped ComplexOrder

namespace Matrix.NormalBorder.Examples

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private def S : Mat 2 := !![0, 1; 0, 0]
private def cyclic : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  fromBlocks S (of fun i _ ↦ if i = 1 then 1 else 0) (of fun _ j ↦ if j = 0 then 1 else 0) 0

private lemma sn : ¬IsStarNormal S := by
  intro h; have e := congrArg (fun T : Mat 2 ↦ T 0 0) h.star_comm_self.eq
  norm_num [S, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at e

private lemma cyclic_normal : IsStarNormal cyclic := by
  constructor; change cyclicᴴ * cyclic = cyclic * cyclicᴴ
  simp only [cyclic, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · fin_cases i <;> fin_cases j <;>
      norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, vecMul, dotProduct]
  · fin_cases i <;>
      norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, vecMul, dotProduct]
  · fin_cases j <;>
      norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, vecMul, dotProduct]
  · norm_num [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

example : cyclic.toBlocks₁₁ = S ∧ IsStarNormal cyclic ∧
    ∃ (C : Mat 2) (d : Fin 2 → ℂ) (μ : ℂ), (1 - Cᴴ * C).PosSemidef ∧ (1 - Cᴴ * C).rank = 1 ∧
      S = C * diagonal d * Cᴴ + μ • 1 :=
  ⟨rfl, cyclic_normal, (completion_iff_factor_and_scaling S sn).1.mp ⟨cyclic, rfl, cyclic_normal⟩⟩

private def W : Mat 3 := !![0, 1, 0; 0, 0, 2; 0, 0, 0]
private lemma defect : Wᴴ * W - W * Wᴴ = diagonal ![-1, -3, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [W, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, diagonal_apply,
      vecMul, dotProduct, map_ofNat]

private lemma full_rank : (Wᴴ * W - W * Wᴴ).rank = 3 := by
  rw [defect]; apply rank_of_det_ne_zero; rw [det_diagonal]; norm_num [Fin.prod_univ_succ]

private lemma no_border : ¬∃ E : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ,
    E.toBlocks₁₁ = W ∧ IsStarNormal E := by
  rintro ⟨E, e, h⟩
  have balance : Eᴴ * E = E * Eᴴ := h.star_comm_self.eq
  rw [← E.fromBlocks_toBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at balance
  have eq := balance.1; rw [e] at eq
  let b := E.toBlocks₁₂; let r := E.toBlocks₂₁
  have fact : Wᴴ * W - W * Wᴴ = fromCols b (-rᴴ) * fromRows bᴴ r := by
    rw [fromCols_mul_fromRows, Matrix.neg_mul]; change Wᴴ * W + rᴴ * r = W * Wᴴ + b * bᴴ at eq
    calc Wᴴ * W - W * Wᴴ = (Wᴴ * W + rᴴ * r) - W * Wᴴ - rᴴ * r := by abel
         _ = _ := by rw [eq]; abel
  have bound := (rank_mul_le_left (fromCols b (-rᴴ)) (fromRows bᴴ r)).trans
    (fromCols b (-rᴴ)).rank_le_card_width
  rw [← fact, full_rank] at bound; norm_num at bound

example : ¬∃ (C : Mat 3) (d : Fin 3 → ℂ) (μ : ℂ), (1 - Cᴴ * C).PosSemidef ∧
    (1 - Cᴴ * C).rank = 1 ∧ W = C * diagonal d * Cᴴ + μ • 1 := by
  have nn : ¬IsStarNormal W := by
    intro h; have z : Wᴴ * W - W * Wᴴ = 0 := sub_eq_zero.mpr h.star_comm_self.eq
    have r := full_rank; rw [z, rank_zero] at r; contradiction
  exact fun h ↦ no_border ((completion_iff_factor_and_scaling W nn).1.mpr h)

end Matrix.NormalBorder.Examples
