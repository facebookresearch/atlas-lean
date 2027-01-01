/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Vacancy bounds for correlated assignment choices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssignmentVacancyFloor
open Finset Set MeasureTheory

/-- **Expected vacancies between two perfect assignments.** Use a finite set of buyers and
rooms, with measurable switch events contained in $(0,1]$. Identify each buyer with its
room in the first assignment and let the permutation $s$ give its room in the second. On a
uniform draw from $(0,1]$, buyer $i$ switches to the second assignment on event $E_i$.
Room $i$ is empty exactly when $i$ switches but $s^{-1}i$ does not. The expected number of
vacant rooms is the sum of these event probabilities, without assuming independent choices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, uses perfect matchings.
This coupled assignment-choice functional is defined here. -/
def vacancies {I : Type*} [Fintype I] (s : Equiv.Perm I) (E : I → Set ℝ) :=
  ∑ i, volume.real (E i \ E (s.symm i))

/-- **Sharp simultaneous vacancy probabilities.** For a finite permutation prescribe a switch
probability $p_i∈[0,1]$ for every buyer. Among all measurable couplings on the common unit
interval, the least expected vacancy count is $\sum_i\max(0,p_i-p_{s^{-1}i})$. One coupling
attains the bound in every individual room. This optimizes collisions without changing any buyer's
marginal assignment law. The two starting perfect assignments need not maximize a welfare score.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, optimizes assignment
weight. The common-randomness vacancy formula is proved here. -/
theorem minimum {I : Type*} [Fintype I] (s : Equiv.Perm I) (p : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    let ok := fun E : I → Set ℝ => ∀ i, MeasurableSet (E i) ∧ E i ⊆ Ioc 0 1 ∧ volume.real (E i)=p i
    let v := fun i => max 0 (p i - p (s.symm i))
    (∃ E, ok E ∧ ∀ i, volume.real (E i \ E (s.symm i)) = v i) ∧
      IsLeast {z : ℝ | ∃ E, ok E ∧ vacancies s E=z} (∑ i, v i) := by
  intro ok v; let E := fun i => Ioc (0 : ℝ) (p i)
  have law : ok E := fun i => ⟨measurableSet_Ioc, Ioc_subset_Ioc_right (hp i).2, by
    dsimp [E]; rw [Real.volume_real_Ioc_of_le (hp i).1, sub_zero]⟩
  have diff (i) : volume.real (E i \ E (s.symm i)) = v i := by
    have eq : E i \ E (s.symm i) = Ioc (p (s.symm i)) (p i) := by
      ext r; simp only [E, Set.mem_sdiff, Set.mem_Ioc]; have := (hp (s.symm i)).1; grind
    rw [eq, Real.volume_real_Ioc, max_comm]
  refine ⟨⟨E, law, diff⟩,⟨⟨E, law, by dsimp only [vacancies]; simp_rw [diff]⟩, ?_⟩⟩
  rintro _ ⟨F, h, rfl⟩; apply sum_le_sum; intro i _
  have fin (j) : volume (F j) ≠ ⊤ := measure_ne_top_of_subset (h j).2.1 (by simp)
  have decomp := measureReal_inter_add_sdiff (μ := volume) (s := F i) (h (s.symm i)).1 (fin i)
  have cap := measureReal_mono (μ := volume) (inter_subset_right : F i ∩ F (s.symm i) ⊆ _) (fin _)
  rw [(h i).2.2] at decomp; rw [(h (s.symm i)).2.2] at cap
  exact max_le measureReal_nonneg (by linarith)

/-- **Variation along cycles and the zero-vacancy test.** For a finite permutation and switch
probabilities in $[0,1]$, the least expected vacancy count is half the sum of absolute
switch-probability changes along the permutation edges. It is zero exactly when each buyer has the
same switch probability as its predecessor, equivalently when the marginal probabilities are
constant around each permutation cycle. Fixed points never contribute to vacancies.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, concerns perfect
assignments. The cycle-variation and zero-vacancy tests are proved here. -/
theorem variation {I : Type*} [Fintype I] (s : Equiv.Perm I) (p : I → ℝ) :
    let d := fun i => p i - p (s.symm i); let m := ∑ i, max 0 (d i)
    2 * m=(∑ i,|d i|) ∧ (m=0 ↔ ∀ i, p i=p (s.symm i)) := by
  intro d m
  have zero : (∑ i, d i)=0 := by dsimp [d]; rw [sum_sub_distrib, s.symm.sum_comp p, sub_self]
  have id (i) : 2 * max 0 (d i)=|d i|+d i := by grind
  have eq : 2 * m=∑ i,|d i| := by
    dsimp [m]; rw [mul_sum]; simp_rw [id, sum_add_distrib, zero, add_zero]
  refine ⟨eq, ?_⟩; constructor
  · intro z; rw [z, mul_zero] at eq
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (d i))).1 eq.symm
    exact fun i => sub_eq_zero.mp (abs_eq_zero.mp (h i (mem_univ _)))
  · intro h; dsimp [m, d]; simp_rw [fun i => sub_eq_zero.mpr (h i)]; simp

end MathlibExt.GameTheory.AssignmentVacancyFloor
