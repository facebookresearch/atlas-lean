/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.CycleCover
import Mathlib.Tactic.NormNum

/-! # The triangle and square walks, including dependence of the two observables -/

noncomputable section
open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.CycleCover
open MathlibExt.Probability.FiniteMarkovChain
open scoped ENNReal
namespace MathlibExtTest.CycleCover

private abbrev square := law (0 : Fin 4)
private abbrev T := cover (n := 1)
private abbrev W := lastVertex (n := 1)
private lemma before : square.real {w | (2 : WithTop ℕ) < T w} = 1 := by
  change (law (0 : Fin 4)).real {w | ((2 : ℕ) : WithTop ℕ) < cover w} = _
  rw [finite_tail]; norm_num [Fin.sum_univ_succ, avoid]
  simp (config := {decide := true}); norm_num
private lemma after3 : square.real {w | (3 : WithTop ℕ) < T w} = 3 / 4 := by
  change (law (0 : Fin 4)).real {w | ((3 : ℕ) : WithTop ℕ) < cover w} = _
  rw [finite_tail]; norm_num [Fin.sum_univ_succ, avoid]
  simp (config := {decide := true}); norm_num

-- At time zero only vertex 0 has been seen. Counting clockwise entrances gives one;
-- counting both directions gives two and would double the boundary term in the tail formula.
example : (univ.filter fun a : Fin 4 ↦ a ≠ 0 ∧ a + 1 = 0).card = 1 ∧
    (univ.filter fun a : Fin 4 ↦ a ≠ 0 ∧ (a + 1 = 0 ∨ a - 1 = 0)).card = 2 := by decide

-- A triangle has mean three and either of the other two vertices is last with mass 1/2.
example (x a : Fin 3) (h : a ≠ x) :
    (∫⁻ w, ENat.toENNReal (cover w) ∂law x) = 3 ∧ (law x).real (Last a) = 1 / 2 := by
  rw [mean_cover, last_probability, ite_eq_right h]; norm_num

-- Starting at zero, the square first covers at step three with probability 1/4.
private lemma at3 : square.real {w | T w = 3} = 1 / 4 := by
  have sub : {w | (3 : WithTop ℕ) < T w} ⊆ {w | (2 : WithTop ℕ) < T w} :=
    fun _ h ↦ lt_trans (by decide : (2 : WithTop ℕ) < 3) h
  have meas : MeasurableSet {w | (3 : WithTop ℕ) < T w} := by
    have eq : {w | (3 : WithTop ℕ) < T w} =
      ⋃ a : Fin 4, {w | (3 : WithTop ℕ) < hittingAfter (fun j (v : ℕ → Fin 4) ↦ v j) {a} 0 w} := by
      ext w; simp [T, cover, Finset.lt_sup_iff]
    rw [eq]; exact MeasurableSet.iUnion (fun a ↦ measurableSet_lt_hittingAfter_coord _ _)
  rw [show {w | T w = 3} = {w | (2 : WithTop ℕ) < T w} \ {w | (3 : WithTop ℕ) < T w} by
    ext w; change T w = 3 ↔ 2 < T w ∧ ¬ 3 < T w; cases e : T w using WithTop.recTopCoe with
    | top => simp
    | coe j =>
      change ((j : WithTop ℕ) = (↑(3 : ℕ) : WithTop ℕ)) ↔
        ((↑(2 : ℕ) : WithTop ℕ) < j ∧ ¬ (↑(3 : ℕ) : WithTop ℕ) < j)
      exact_mod_cast (show j = 3 ↔ 2 < j ∧ ¬ 3 < j by omega),
    measureReal_sdiff sub meas, before, after3]; norm_num

-- Opposite is a possible last target overall but not at time three. This tests that
-- the two conclusions are marginals, not an independence assertion.
example : (∫⁻ w, ENat.toENNReal (T w) ∂square) = 6 ∧ square.real {w | T w = 3} = 1 / 4 ∧
    square.real {w | W w = 2} = 1 / 3 ∧ square.real {w | T w = 3 ∧ W w = 2} = 0 := by
  refine ⟨?_, at3, ?_, ?_⟩
  · rw [mean_cover]; norm_num
  · have h := (last_law (0 : Fin 4)).measureReal_eq (p := fun i ↦ i = 2) (measurableSet_singleton 2)
    change square.real {w | W w = 2} =
      (Measure.uniformOfFinset (univ.erase (0 : Fin 4))).real {2} at h
    rw [h, measureReal_def, Measure.uniformOfFinset_apply_singleton]
    rw [ite_eq_left (by decide), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    norm_num
  · have zero : square.real {w | w 3 = 2} = 0 := by
      rw [measureReal_def, measureReal_eval_eq_matPow]
      change (chain 1).matPow 3 0 2 = 0
      norm_num [StochasticMatrix.matPow, chain, Fin.sum_univ_succ]
      simp (config := {decide := true})
    apply le_antisymm _ measureReal_nonneg
    have sub : {w | T w = 3 ∧ W w = 2} ⊆ {w : ℕ → Fin 4 | w 3 = 2} := by
      rintro w ⟨eq, hw⟩; change w ((T w).untopD 0) = 2 at hw; rw [eq] at hw; exact hw
    exact (measureReal_mono (μ := square) sub (measure_ne_top _ _)).trans zero.le

end MathlibExtTest.CycleCover
