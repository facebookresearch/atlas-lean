/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.DirectedDistanceFit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Directed walking times and an obstruction that needs three edges -/

open Set Metric

namespace DirectedDistanceFitTest

-- Labels 0,1,2 denote A,B,C in Lebl I v6.3, §7.1, Exercise 7.1.4, p. 262.
private def time (x y : Fin 3) : ℝ := ![![0, 5, 10], ![5, 0, 15], ![5, 7, 0]] x y

-- The given times do not define a metric: the uphill and downhill values disagree.
example : ¬ ∃ d : MetricSpace (Fin 3), ∀ x y, d.dist x y = time x y := by
  rintro ⟨d, hd⟩
  have h := d.dist_comm 1 2
  rw [hd, hd] at h
  norm_num [time] at h

private theorem best_campus : IsLeast {e : ℝ | ∃ d : PseudoMetricSpace (Fin 3),
    ∀ x y, |d.dist x y - time x y| ≤ e} 4 := by
  apply isLeast_error_of_directed_triangle time
  · intro i; fin_cases i <;> norm_num [time]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [time]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [time]
  · exact ⟨1, 2, by norm_num [time]⟩

-- Four minutes is optimal even when restricted to genuine metrics (not just pseudometrics).
-- The positions 5,0,11 on a line attain it simultaneously for all six directed entries.
example : IsLeast {e : ℝ | ∃ d : MetricSpace (Fin 3), ∀ x y, |d.dist x y - time x y| ≤ e} 4 := by
  let p : Fin 3 → ℝ := ![5, 0, 11]
  have hi : Function.Injective p := by
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num [p] at *
  let d := MetricSpace.induced p hi Real.metricSpace
  refine ⟨⟨d, ?_⟩, ?_⟩
  · intro x y; change |dist (p x) (p y) - time x y| ≤ 4
    fin_cases x <;> fin_cases y <;> norm_num [Real.dist_eq, p, time]
  · rintro e ⟨g, hg⟩; exact best_campus.2 ⟨g.toPseudoMetricSpace, hg⟩

-- Symmetric four-point data: all one-edge and triangle tests at tolerance 1 pass, but a
-- three-edge chain prevents a uniform fit at that tolerance.
private def longTrip (x y : Fin 4) : ℝ :=
  ![![0, 1, 5, 9], ![1, 0, 1, 5], ![5, 1, 0, 1], ![9, 5, 1, 0]] x y

private theorem long_nonneg (x y : Fin 4) : 0 ≤ longTrip x y := by
  fin_cases x <;> fin_cases y <;> norm_num [longTrip]

private theorem long_diag (x : Fin 4) : longTrip x x = 0 := by fin_cases x <;> norm_num [longTrip]

example : (∀ x y, longTrip x y = longTrip y x) ∧
    (∀ x y z, longTrip x z ≤ longTrip x y + longTrip y z + 3) ∧
      ¬ ∃ d : PseudoMetricSpace (Fin 4), ∀ x y, |d.dist x y - longTrip x y| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [longTrip]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [longTrip]
  · intro h
    have hc := (exists_pseudometric_fit_iff_chain longTrip long_nonneg long_diag zero_le_one).mp h
    have H := hc 0 3 [1, 2]
    norm_num [List.foldr, longTrip] at H

-- The supremum formula agrees with the independently computed campus optimum.
example :
    let chainCost := fun (w : Fin 3 → Fin 3 → ℝ) (x : Fin 3) (l : List (Fin 3)) (y : Fin 3) ↦
      l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x
    sSup (insert 0 {r : ℝ | ∃ x y l, r = (time x y - chainCost
    (fun a b ↦ min (time a b) (time b a)) x l y) / (l.length + 2 : ℝ)}) = 4 := by
  apply (isLeast_uniform_error_chain_defects time ?_ ?_ ?_).unique best_campus
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [time]
  · intro i; fin_cases i <;> norm_num [time]
  · exact ⟨15, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [time]⟩

-- At zero tolerance all-zero costs admit an exact pseudometric, even on distinct labels.
example : ∃ d : PseudoMetricSpace Bool, ∀ x y, |d.dist x y - 0| ≤ 0 := by
  apply (exists_pseudometric_fit_iff_chain (fun _ _ : Bool ↦ (0 : ℝ)) (by simp) (by simp)
    (le_refl 0)).mpr
  intro x y l
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simpa [List.foldr] using ih a

end DirectedDistanceFitTest
