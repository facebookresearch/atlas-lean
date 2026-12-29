/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.BoxTranslationOverlap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

open BoxIntegral BoxTranslationOverlap Set MeasureTheory

-- Jiří Lebl, Basic Analysis II, v6.3, §10.1, Exercise 10.1.10, p. 101, https://www.jirka.org/ra/.
-- The integrating tagged box has positive sides. If the book's domain rectangle has a zero
-- side instead, all Darboux cells have zero volume. No nondegeneracy is needed for the indicator.
example (n : ℕ) (I : Box (Fin n)) (a b : Fin n → ℝ) :
    HasIntegral I IntegrationParams.Riemann ((Icc a b).indicator fun _ => (1 : ℝ))
      BoxAdditiveMap.volume (volume.real (Box.Icc I ∩ Icc a b)) := by
  rw [Box.Icc_def, Icc_inter_Icc, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simpa only [ENNReal.toReal_ofReal', Pi.inf_apply, Pi.sup_apply] using indicator_integral I a b

-- For a rectangle of widths 3 and 2, the directional loss in direction (1,−2) is
-- 1·2 + 2·3 = 8. The absolute values prevent the opposite coordinate signs from cancelling.
example : let u : Fin 2 → ℝ := ![3, 2]
    let v : Fin 2 → ℝ := ![1, -2]
    HasDerivWithinAt (fun t : ℝ => volume.real (Icc 0 u ∩ Icc (t • v) (u + t • v))) (-8)
      (Ici 0) 0 := by
  intro u v
  have hp (i : Fin 2) : (0 : Fin 2 → ℝ) i < u i := by fin_cases i <;> norm_num [u]
  have h := right_slope hp v
  have herase : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  norm_num [Fin.sum_univ_two, Finset.univ_fin2, herase, u, v] at h ⊢; exact h

-- A boundary contact is not positive overlap. Distinct degenerate rectangles also have
-- identical (zero) profiles, which is why the reconstruction theorem assumes positive widths.
example : let u : Fin 2 → ℝ := ![3, 2]
    let h : Fin 2 → ℝ := ![3, 0]
    (Icc (0 : Fin 2 → ℝ) u ∩ Icc h (u + h)).Nonempty ∧
      volume.real (Icc (0 : Fin 2 → ℝ) u ∩ Icc h (u + h)) = 0 := by
  intro u h
  refine ⟨⟨h, ⟨fun i => ?_, fun i => ?_⟩, le_rfl, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [h, u]
  · fin_cases i <;> norm_num [h, u]
  · fin_cases i <;> norm_num [h, u]
  · simpa [u, h, Fin.prod_univ_two] using overlap_product (0 : Fin 2 → ℝ) u h

example (h : Fin 2 → ℝ) : let u : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → ℝ := ![0, 2]
    u ≠ v ∧ volume.real (Icc 0 u ∩ Icc h (u + h)) = volume.real (Icc 0 v ∩ Icc h (v + h)) := by
  intro u v
  refine ⟨fun he => ?_, ?_⟩
  · have := congrFun he 1; norm_num [u, v] at this
  · have hu := overlap_product (0 : Fin 2 → ℝ) u h
    have hv := overlap_product (0 : Fin 2 → ℝ) v h
    have eqprod : (∏ i, max (u i - (0 : Fin 2 → ℝ) i - |h i|) 0) =
        ∏ i, max (v i - (0 : Fin 2 → ℝ) i - |h i|) 0 := by simp [u, v, Fin.prod_univ_two]
    simpa only [zero_add] using hu.trans (eqprod.trans hv.symm)
