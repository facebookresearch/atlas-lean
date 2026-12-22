/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Resampling.CyclicShiftTest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks on synthetic numeric matrices -/

open Finset MathlibExt.Probability.Statistics.CyclicShift

namespace MathlibExtTest.Probability.Statistics.CyclicShift

-- A uniform offset vector gives independent uniform cyclic offsets to the rows.
example (n m : ℕ) [NeZero m] :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m)) =
      MeasureTheory.Measure.pi
        (fun _ : Fin n => ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) := by
  simpa using (ProbabilityTheory.uniformOn_pi (f := fun _ : Fin n => (Set.univ : Set (Fin m))))

private def aligned : Fin 2 → Fin 2 → ℝ := fun _ => ![2, 0]
private def stagger : Fin 2 → Fin 2 := ![0, 1]

private theorem max_two (X : Fin 2 → Fin 2 → ℝ) :
    maxColumnSum X = max (X 0 0 + X 1 0) (X 0 1 + X 1 1) := by
  simp [maxColumnSum, univ_fin2, sup'_insert (singleton_nonempty _)]

private theorem min_two (X : Fin 2 → Fin 2 → ℝ) :
    minColumnSum X = min (X 0 0 + X 1 0) (X 0 1 + X 1 1) := by
  simp [minColumnSum, univ_fin2, inf'_insert (singleton_nonempty _)]

-- A non-involutive shift distinguishes left from right and checks wraparound.
example : shift (fun _ : Fin 1 => (1 : Fin 3)) (fun _ => ![5, 7, -1]) 0 0 = 7 ∧
    shift (fun _ : Fin 1 => (1 : Fin 3)) (fun _ => ![5, 7, -1]) 0 2 = 5 := by
  constructor <;> rfl

private theorem aligned_max : maxColumnSum aligned = 4 := by
  norm_num [max_two, aligned, max_def]

private theorem stagger_max : maxColumnSum (shift stagger aligned) = 2 := by
  norm_num [max_two, shift, stagger, aligned, max_def, Fin.reduceFinMk]

example : maxColumnSum (shift stagger aligned) ≠ maxColumnSum aligned := by
  norm_num [aligned_max, stagger_max]

example : minColumnSum aligned = 0 ∧ minColumnSum (shift stagger aligned) = 2 := by
  norm_num [min_two, shift, stagger, aligned, min_def, Fin.reduceFinMk]

example : maxColumnSum (shift (fun _ => 1) aligned) = 4 :=
  (synchronizedInvariant_maxColumnSum aligned 1).trans aligned_max

-- Of the four independent offset pairs, precisely the two with equal coordinates hit 4.
private theorem hit_iff (k : Fin 2 → Fin 2) :
    maxColumnSum aligned ≤ maxColumnSum (shift k aligned) ↔ k 0 = k 1 := by
  rw [aligned_max, max_two]
  generalize ha : k 0 = a
  generalize hb : k 1 = b
  simp only [shift, aligned]
  rw [ha, hb]
  fin_cases a <;> fin_cases b <;> norm_num [max_def]

example : exactTail maxColumnSum aligned = 1 / 2 := by
  rw [exactTail_eq_offset_fraction, filter_congr (fun k _ => hit_iff k)]
  have h : (univ.filter (fun k : Fin 2 → Fin 2 => k 0 = k 1)).card = 2 := by decide +kernel
  norm_num [h]

-- Three misses give the floor, not the zero empirical tail or the plus-one value 1/4.
example : monteCarlo maxColumnSum aligned (fun _ : Fin 3 => stagger) = 1 / 3 := by
  norm_num [monteCarlo, aligned_max, stagger_max, max_def]

-- One tie and two misses: 1/3, not the plus-one value 1/2.
example : monteCarlo maxColumnSum aligned (fun i : Fin 3 => if i = 0 then 0 else stagger) =
    1 / 3 := by
  rw [monteCarlo, filter_congr (q := (· = 0))]
  · norm_num [filter_eq']
  · intro i _
    split_ifs <;> norm_num [*, aligned_max, stagger_max]

/-- All draws tie for a one-column matrix, regardless of the statistic. -/
public theorem oneColumn (X : Fin 2 → Fin 1 → ℝ) (T : (Fin 2 → Fin 1 → ℝ) → ℝ)
    (k : Fin 4 → Fin 2 → Fin 1) : monteCarlo T X k = 1 := by
  have hz (i : Fin 4) : k i = 0 := Subsingleton.elim _ _
  norm_num [monteCarlo, hz]

-- A positive draw count of one forces the reported value to 1 even for a miss.
example : monteCarlo maxColumnSum aligned (fun _ : Fin 1 => stagger) = 1 := by
  norm_num [monteCarlo, aligned_max, stagger_max]

-- A constant second row gives a nontrivial stabilizer: four offset pairs, two matrices.
private def repeated : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 0]]

private theorem repeated_shift (k : Fin 2 → Fin 2) :
    shift k repeated = shift (fun _ => k 0) repeated := by
  funext i j
  fin_cases i
  · rfl
  · change (![0, 0] : Fin 2 → ℝ) (j + k 1) = ![0, 0] (j + k 0)
    generalize j + k 1 = a
    generalize j + k 0 = b
    fin_cases a <;> fin_cases b <;> rfl

private theorem repeated_orbit : orbit repeated = {repeated, shift (fun _ => 1) repeated} := by
  classical
  ext Y
  simp only [orbit, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    rw [repeated_shift]
    generalize k 0 = a
    fin_cases a
    · exact Or.inl (shift_zero _)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, shift_zero _⟩
    · exact ⟨fun _ => 1, rfl⟩

private theorem repeated_ne : repeated ≠ shift (fun _ => 1) repeated := by
  intro h
  have eq := congrFun (congrFun h 0) 0
  norm_num [repeated, shift] at eq

example : (orbit repeated).card = 2 ∧ Fintype.card (Fin 2 → Fin 2) = 4 := by
  classical
  simp [repeated_orbit, repeated_ne]

-- A single distinct matrix hits this inclusive tail, so the mass is 1/2 rather than 1/4.
example : exactTail (fun Y => Y 0 0) repeated = 1 / 2 := by
  classical
  have miss : ¬ repeated 0 0 ≤ shift (fun _ => 1) repeated 0 0 := by
    norm_num [repeated, shift]
  rw [exactTail, repeated_orbit]
  simp [filter_insert, filter_singleton, miss, repeated_ne]

-- Two ties and a miss must exceed the floor; a constant-floor implementation would fail.
example : monteCarlo maxColumnSum aligned (fun i : Fin 3 => if i = 0 then stagger else 0) =
    2 / 3 := by
  rw [monteCarlo, filter_congr (q := (· ≠ 0))]
  · have h : (univ.filter (· ≠ (0 : Fin 3))).card = 2 := by decide
    norm_num [h, max_def]
  · intro i _
    split_ifs <;> norm_num [*, aligned_max, stagger_max]

-- A lower-tail minimum is tested by negating it; a staggered draw raises the minimum.
example : monteCarlo (fun X => -minColumnSum X) aligned (fun _ : Fin 3 => stagger) =
    1 / 3 := by
  have ha : minColumnSum aligned = 0 := by norm_num [min_two, aligned, min_def]
  have hs : minColumnSum (shift stagger aligned) = 2 := by
    norm_num [min_two, shift, stagger, aligned, min_def]
  norm_num [monteCarlo, ha, hs, max_def]

-- With no rows there is just one offset vector; an arbitrary statistic always ties.
example (X : Fin 0 → Fin 3 → ℝ) (T : (Fin 0 → Fin 3 → ℝ) → ℝ) : exactTail T X = 1 := by
  have hz (k : Fin 0 → Fin 3) : k = 0 := Subsingleton.elim _ _
  rw [exactTail_eq_offset_fraction, filter_true_of_mem (fun k _ => ?_)]
  · simp
  · rw [hz k, shift_zero]

end MathlibExtTest.Probability.Statistics.CyclicShift
