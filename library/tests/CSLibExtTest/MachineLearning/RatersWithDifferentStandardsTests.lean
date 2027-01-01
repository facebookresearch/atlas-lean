/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RatersWithDifferentStandards
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Raters with different standards: tests

* One rater who grades every answer: the averages compare the qualities exactly.
* One answer: its difference with itself is determined, whatever the grades.
* Two components: two raters who graded different answers; the difference of the answers is not
  determined, and two explanations of the grades show it.
* A chain of three answers and two raters: the qualities are determined up to one constant.
* The examples with numbers: the raw averages of the second example are right for equal
  offsets, and the centered averages are not.
* Independent Gaussian offsets and noises with the specified variances satisfy the distributional
  hypotheses; with both variances `1`, six separate pairs match the variance of three same-rater
  differences.
-/

namespace CSLibExtTest.MachineLearning.RatersWithDifferentStandardsTests

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.RatersWithDifferentStandards

/-! ### One rater -/

-- One rater who grades the three answers: the averages compare the qualities exactly.
example (u : Fin 3 → ℝ) (o : Unit → ℝ) (a b : Fin 3) :
    averageGrade (univ : Finset (Unit × Fin 3)) (fun r a => u a + o r) a -
      averageGrade (univ : Finset (Unit × Fin 3)) (fun r a => u a + o r) b = u a - u b :=
  (averageGrade_offsets univ u o a).2 (fun p => mem_univ p) b

/-! ### One answer -/

-- With one answer, its difference with itself is determined by any grades.
example (E : Finset (Fin 2 × Unit)) (u u' : Unit → ℝ) (o o' : Fin 2 → ℝ)
    (h : ∀ p ∈ E, u p.2 + o p.1 = u' p.2 + o' p.1) : u () - u () = u' () - u' () :=
  ((difference_determined_iff E).1 () ()).2 (SimpleGraph.Reachable.refl _) u u' o o' h

/-! ### Two components -/

-- The rater `0` graded only the answer `0` and the rater `1` only the answer `1`: the grades
-- `u + o = 0` are also given by the qualities `1, 0` with the offsets `-1, 0`, so the difference of
-- the two answers is not determined, and they are not connected.
example : let E : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    (∀ p ∈ E, (fun _ => (0 : ℝ)) p.2 + (fun _ => (0 : ℝ)) p.1 = ![1, 0] p.2 + ![-1, 0] p.1) ∧
      (0 : ℝ) - 0 ≠ ![(1 : ℝ), 0] 0 - ![1, 0] 1 ∧
      ¬ (gradeGraph E).Reachable (.inr 0) (.inr 1) := by
  intro E
  have hgr : ∀ p ∈ E, (fun _ => (0 : ℝ)) p.2 + (fun _ => (0 : ℝ)) p.1 =
      ![1, 0] p.2 + ![-1, 0] p.1 := by
    intro p hp
    simp only [E, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  refine ⟨hgr, by norm_num, fun h => ?_⟩
  have := ((difference_determined_iff E).1 0 1).2 h (fun _ => 0) ![1, 0] (fun _ => 0) ![-1, 0] hgr
  norm_num at this

/-! ### A chain of three answers and two raters -/

-- The rater `0` graded the answers `0, 1` and the rater `1` the answers `1, 2`: any two
-- explanations of the grades differ by one constant on the answers.
example (u u' : Fin 3 → ℝ) (o o' : Fin 2 → ℝ)
    (h : ∀ p ∈ ({(0, 0), (0, 1), (1, 1), (1, 2)} : Finset (Fin 2 × Fin 3)),
      u p.2 + o p.1 = u' p.2 + o' p.1) :
    ∃ t, ∀ a, u' a = u a + t := by
  set E : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (1, 1), (1, 2)}
  have adj : ∀ p ∈ E, (gradeGraph E).Reachable (.inl p.1) (.inr p.2) := fun p hp =>
    (SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨by simp, Or.inl ⟨p, hp, rfl, rfl⟩⟩).reachable
  have h00 := adj (0, 0) (by decide)
  have h01 := adj (0, 1) (by decide)
  have h11 := adj (1, 1) (by decide)
  have h12 := adj (1, 2) (by decide)
  have hall : ∀ a, (gradeGraph E).Reachable (.inr 1) (.inr a) := by
    intro a
    fin_cases a
    · exact h01.symm.trans h00
    · rfl
    · exact h11.symm.trans h12
  obtain ⟨t, ht, -⟩ := (difference_determined_iff E).2
    (fun a b => (hall a).symm.trans (hall b)) u u' o o' h
  exact ⟨t, ht⟩

/-! ### The examples with numbers -/

-- In the first example the averages are `9/2 < 13/2` while the qualities are `6 > 5`.
example : let E : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1), (2, 0), (2, 1)}
    averageGrade E (fun r a => ![(6 : ℝ), 5] a + ![-3, 3, 0] r) 0 <
      averageGrade E (fun r a => ![(6 : ℝ), 5] a + ![-3, 3, 0] r) 1 := by
  obtain ⟨h0, h1, -⟩ := averageGrade_example
  intro E
  rw [h0, h1]
  norm_num

-- In the second example equal offsets preserve the raw ordering of qualities `6 > 5`, whereas the
-- centered averages satisfy `1/2 < 1`.
example : let E : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (1, 1), (1, 2)}
    averageGrade E (fun _ a => ![(6 : ℝ), 5, 0] a) 0 = 6 ∧
      averageGrade E (fun _ a => ![(6 : ℝ), 5, 0] a) 1 = 5 ∧
      centeredAverage E (fun r a => ![(6 : ℝ), 5, 0] a + (fun _ => 0) r) 0 <
        centeredAverage E (fun r a => ![(6 : ℝ), 5, 0] a + (fun _ => 0) r) 1 := by
  intro E
  have ha0 : ({p ∈ E | p.2 = 0} : Finset (Fin 2 × Fin 3)) = {(0, 0)} := by decide
  have ha1 : ({p ∈ E | p.2 = 1} : Finset (Fin 2 × Fin 3)) = {(0, 1), (1, 1)} := by decide
  obtain ⟨h0, h1, -, -⟩ := centeredAverage_example (fun _ => 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [averageGrade, ha0, sum_singleton, card_singleton]
    norm_num
  · rw [averageGrade, ha1, sum_pair (by decide), card_pair (by decide)]
    norm_num
  · rw [h0, h1]
    norm_num

/-! ### Variances -/

-- A coordinate of a product of probability measures on the real line has the variance of its
-- factor.
@[nolint docBlame]
theorem variance_coord {ι : Type} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    variance (fun ω : ι → ℝ => ω i) (Measure.pi μ) = variance id (μ i) := by
  change variance (id ∘ fun ω : ι → ℝ => ω i) _ = _
  rw [← variance_map, (measurePreserving_eval μ i).map_eq]
  · rw [(measurePreserving_eval μ i).map_eq]
    exact measurable_id.aemeasurable
  · exact (measurable_pi_apply i).aemeasurable

-- Independent Gaussian noises of variance `s2` satisfy the hypotheses of the within design.
example (m : ℕ) (s2 : NNReal) (x y : ℝ) (O : Fin m → (Fin m × Bool → ℝ) → ℝ) :
    variance (fun ω => (1 / m : ℝ) * ∑ i, ((x + O i ω + ω (i, true)) -
      (y + O i ω + ω (i, false)))) (Measure.pi fun _ => gaussianReal 0 s2) = 2 * s2 / m := by
  refine (variance_within_between (P := Measure.pi fun _ : Fin m × Bool => gaussianReal 0 s2)
    x y s2 0).1 m O (fun k ω => ω k) (fun k => ?_) (fun k l hkl => ?_) (fun k => ?_)
  · exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ k)
  · exact (iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable).indepFun hkl
  · rw [variance_coord]
    exact variance_id_gaussianReal

-- Independent Gaussian offsets of variance `t2` and noises of variance `s2` satisfy the
-- hypotheses of the between design.
example (n : ℕ) (s2 t2 : NNReal) (x y : ℝ) :
    let P : Measure ((Bool × Fin n) ⊕ (Bool × Fin n) → ℝ) :=
      Measure.pi (Sum.elim (fun _ => gaussianReal 0 t2) fun _ => gaussianReal 0 s2)
    variance (fun ω => (1 / n : ℝ) * ∑ i, (x + ω (.inl (true, i)) + ω (.inr (true, i))) -
      (1 / n : ℝ) * ∑ j, (y + ω (.inl (false, j)) + ω (.inr (false, j)))) P =
        2 * (t2 + s2) / n := by
  intro P
  have hμ : ∀ k, IsProbabilityMeasure
      ((Sum.elim (fun _ => gaussianReal 0 t2) fun _ => gaussianReal 0 s2 :
        (Bool × Fin n) ⊕ (Bool × Fin n) → Measure ℝ) k) := by
    rintro (k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have key := (variance_within_between (P := P) x y s2 t2).2.1 n (fun k ω => ω (.inl k))
    (fun k ω => ω (.inr k))
  have hZ : Sum.elim (fun k (ω : (Bool × Fin n) ⊕ (Bool × Fin n) → ℝ) => ω (.inl k))
      (fun k ω => ω (.inr k)) = fun k ω => ω k := by
    funext k
    rcases k with k | k <;> rfl
  rw [hZ] at key
  refine key (fun k => ?_) (fun k l hkl => ?_) (fun k => ?_) (fun k => ?_)
  · rcases k with k | k
    · exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ (Sum.inl k))
    · exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ (Sum.inr k))
  · exact (iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable).indepFun hkl
  · rw [variance_coord]
    exact variance_id_gaussianReal
  · rw [variance_coord]
    exact variance_id_gaussianReal

-- With the variances `1` and `1`, six pairs of different raters do as well as three raters who
-- grade both answers, and five pairs do not.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    (2 * (1 + 1) / (6 : ℕ) ≤ 2 * (1 : ℝ) / (3 : ℕ)) ∧
      ¬ (2 * (1 + 1) / (5 : ℕ) ≤ 2 * (1 : ℝ) / (3 : ℕ)) := by
  have h := (variance_within_between (P := P) 0 0 1 1).2.2
  refine ⟨(h 3 6 (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h5 => ?_⟩
  have := (h 3 5 (by norm_num) (by norm_num) (by norm_num)).1 h5
  norm_num at this

end CSLibExtTest.MachineLearning.RatersWithDifferentStandardsTests
