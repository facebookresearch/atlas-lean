/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatSourceMixture
import Mathlib.Data.Fin.VecNotation

/-! # A two-flat mixture on three outcomes -/

namespace FlatSourceMixtureTests

open Finset PMF
open scoped ENNReal

private abbrev PairSet := {s : Finset (Fin 3) // s.card = 2}
private def left : PairSet := ⟨{0, 1}, by decide⟩
private def right : PairSet := ⟨{1, 2}, by decide⟩
private def pick (j : Fin 3) : PairSet := if j = 0 then left else right
private noncomputable def weights := (uniformFintype (Fin 3)).map pick
private noncomputable def flat (s : PairSet) :=
  uniformFinset s.val (card_pos.mp (by omega : 0 < s.val.card))
private noncomputable def source := weights.bind flat

-- Choose {0,1} with probability 1/3 and {1,2} with probability 2/3.
example : (weights left).toReal = 1 / 3 ∧ (weights right).toReal = 2 / 3 := by
  have hn : left ≠ right := by decide
  constructor <;> rw [weights, PMF.map_apply, tsum_fintype, Fin.sum_univ_three] <;>
    norm_num [pick, uniformFintype_apply, hn, Ne.symm hn, ENNReal.toReal_add]

-- The overlap at 1 saturates the cap. The other atoms have different, strictly smaller masses.
private lemma masses (i : Fin 3) : (source i).toReal = ![1 / 6, 1 / 2, 1 / 3] i := by
  rw [source, weights, bind_map, bind_apply, tsum_fintype]
  change (∑ j, uniformFintype (Fin 3) j * flat (pick j) i).toReal = _
  rw [ENNReal.toReal_sum (fun j _ ↦
    ENNReal.mul_ne_top ((uniformFintype (Fin 3)).apply_ne_top j) ((flat (pick j)).apply_ne_top i)),
    Fin.sum_univ_three]
  fin_cases i <;> norm_num [flat, pick, left, right, uniformFinset_apply,
    uniformFintype_apply, ENNReal.toReal_mul]

example : (∀ i, (source i).toReal ≤ 1 / 2) ∧
    ¬∃ W : PMF {s : Finset (Fin 3) // s.card = 3},
      W.bind (fun s ↦ uniformFinset s.val (card_pos.mp (by omega : 0 < s.val.card))) = source := by
  constructor
  · intro i; rw [masses]; fin_cases i <;> norm_num
  · intro ⟨W, h⟩
    have bound := (capped_iff_flat_mixture source 3 (by decide)).mpr ⟨W, h⟩ (1 : Fin 3)
    rw [masses] at bound
    norm_num at bound

-- Under a 1/2 cap the expected value of this signed test is at most 3, the mean of 4 and 2.
example (p : PMF (Fin 3)) (hp : ∀ i, (p i).toReal ≤ (2 : ℝ)⁻¹) :
    ∑ i, (p i).toReal * (![-3, 4, 2] : Fin 3 → ℝ) i ≤ 3 := by
  obtain ⟨S, _, h⟩ := exists_flat_test_maximizer (α := Fin 3) 2 (by decide) (by decide)
    (![-3, 4, 2] : Fin 3 → ℝ)
  refine (h p hp).trans ?_
  have hmax : ∀ s : PairSet, (∑ i ∈ s.val, (![-3, 4, 2] : Fin 3 → ℤ) i) ≤ 6 := by decide +kernel
  have hr : (∑ i ∈ S.val, (((![-3, 4, 2] : Fin 3 → ℤ) i : ℤ) : ℝ)) ≤ 6 := by
    exact_mod_cast hmax S
  have he (i : Fin 3) : (((![-3, 4, 2] : Fin 3 → ℤ) i : ℤ) : ℝ) =
      (![-3, 4, 2] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num
  simp_rw [he] at hr
  norm_num
  linarith

end FlatSourceMixtureTests
