/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.SecondMomentMethod

import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# De Caen's lower bound for a finite union

For a finite family of measurable events in a probability space, this module proves de Caen's
lower bound on the probability of their union. The proof applies the second-moment method to a
weighted sum of indicators, with each event weighted by its probability divided by its total
overlap.
Although the theorem is stated for a probability measure to reuse the existing second-moment
lemma, the inequality is homogeneous and also holds for finite measures after normalization.

## References

* D. de Caen, *A lower bound on the probability of a union*, Discrete Mathematics 169 (1997)
  (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.Combinatorics.SecondMomentMethod

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- **De Caen's lower bound for a union.** Let $A_i$, for $i$ in a finite type, be measurable
events in a probability space. Then
$$
\sum_i \frac{\Pr(A_i)^2}{\sum_j \Pr(A_i \cap A_j)}
  \le \Pr\!\left(\bigcup_i A_i\right).
$$
A denominator vanishes exactly for a zero-probability event, whose term is $0/0=0$ by Lean's
convention.

Source: derived here. Background: D. de Caen, *A lower bound on the probability of a union*,
Discrete Mathematics 169 (1997) (not read; unverified). -/
theorem sum_measureReal_sq_div_sum_inter_le_measureReal_iUnion
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i, μ.real (A i) ^ 2 / ∑ j, μ.real (A i ∩ A j)) ≤ μ.real (⋃ i, A i) := by
  classical
  let p : ι → ℝ := fun i => μ.real (A i)
  let b : ι → ℝ := fun i => ∑ j, μ.real (A i ∩ A j)
  let w : ι → ℝ := fun i => p i / b i
  let S : ℝ := ∑ i, p i ^ 2 / b i
  let Y : Ω → ℝ := fun ω => ∑ i, w i * (A i).indicator (fun _ => (1 : ℝ)) ω
  change S ≤ μ.real (⋃ i, A i)
  have hb0 (i : ι) : 0 ≤ b i :=
    Finset.sum_nonneg fun j _ => measureReal_nonneg
  have hw0 (i : ι) : 0 ≤ w i := div_nonneg measureReal_nonneg (hb0 i)
  have hY0 : 0 ≤ᵐ[μ] Y := ae_of_all μ fun ω => by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hindicator (i : ι) : MemLp ((A i).indicator (fun _ => (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator (hA i).nullMeasurableSet
  have hY : MemLp Y 2 μ := by
    exact memLp_finsetSum Finset.univ fun i _ => (hindicator i).const_mul (w i)
  have hEY : (∫ ω, Y ω ∂μ) = S := by
    rw [integral_finsetSum Finset.univ fun i _ =>
      ((integrable_const (1 : ℝ)).indicator (hA i)).const_mul (w i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have hi := integral_indicator_one (μ := μ) (hA i)
    rw [show (∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real (A i) by
      simpa [Pi.one_def] using hi]
    dsimp only [w, p]
    ring
  have hYsq : (fun ω => Y ω ^ 2) = fun ω =>
      ∑ i, ∑ j, w i * w j * (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp only [Y, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij := congrFun (Set.inter_indicator_one (s := A i) (t := A j) (M₀ := ℝ)) ω
    rw [show (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω =
      (A i).indicator (fun _ => (1 : ℝ)) ω *
        (A j).indicator (fun _ => (1 : ℝ)) ω by simpa [Pi.one_def] using hij]
    ring
  have htermInt (i j : ι) : Integrable (fun ω =>
      w i * w j * (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))).const_mul (w i * w j)
  have hEY2 : (∫ ω, Y ω ^ 2 ∂μ) =
      ∑ i, ∑ j, w i * w j * μ.real (A i ∩ A j) := by
    rw [hYsq, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => htermInt i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ fun j _ => htermInt i j]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    have hij := integral_indicator_one (μ := μ) ((hA i).inter (hA j))
    rw [show (∫ ω, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω ∂μ) =
      μ.real (A i ∩ A j) by simpa [Pi.one_def] using hij]
  have hpair (i j : ι) :
      2 * (w i * w j * μ.real (A i ∩ A j)) ≤
        (w i ^ 2 + w j ^ 2) * μ.real (A i ∩ A j) := by
    have hs := sq_nonneg (w i - w j)
    have hq : 0 ≤ μ.real (A i ∩ A j) := measureReal_nonneg
    nlinarith
  have hsumPair :
      ∑ i, ∑ j, 2 * (w i * w j * μ.real (A i ∩ A j)) ≤
        ∑ i, ∑ j, (w i ^ 2 + w j ^ 2) * μ.real (A i ∩ A j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have hfirst : (∑ i, ∑ j, w i ^ 2 * μ.real (A i ∩ A j)) =
      ∑ i, w i ^ 2 * b i := by
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, w i ^ 2 * μ.real (A i ∩ A j)) =
      w i ^ 2 * ∑ j, μ.real (A i ∩ A j)
    rw [Finset.mul_sum]
  have hsecond : (∑ i, ∑ j, w j ^ 2 * μ.real (A i ∩ A j)) =
      ∑ i, w i ^ 2 * b i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i, w j ^ 2 * μ.real (A i ∩ A j)) =
      w j ^ 2 * ∑ i, μ.real (A j ∩ A i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_comm]
  have hweighted (i : ι) : w i ^ 2 * b i = p i ^ 2 / b i := by
    change (p i / b i) ^ 2 * b i = p i ^ 2 / b i
    by_cases hi : b i = 0
    · simp [hi]
    · field_simp [hi]
  have hweightedSum : (∑ i, w i ^ 2 * b i) = S := by
    change (∑ i, w i ^ 2 * b i) = ∑ i, p i ^ 2 / b i
    exact Finset.sum_congr rfl fun i _ => hweighted i
  have hrhs : (∑ i, ∑ j, (w i ^ 2 + w j ^ 2) * μ.real (A i ∩ A j)) = 2 * S := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hfirst, hsecond, hweightedSum]
    ring
  have hlhs : (∑ i, ∑ j, 2 * (w i * w j * μ.real (A i ∩ A j))) =
      2 * ∫ ω, Y ω ^ 2 ∂μ := by
    rw [hEY2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hEY2le : (∫ ω, Y ω ^ 2 ∂μ) ≤ S := by
    rw [hlhs, hrhs] at hsumPair
    linarith
  have hS0 : 0 ≤ S := by
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hb0 i)
  have hposSub : {ω | 0 < Y ω} ⊆ ⋃ i, A i := by
    intro ω hω
    by_contra hnot
    have hmem (i : ι) : ω ∉ A i := fun hi => hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
    simp only [Set.mem_ofPred_eq] at hω
    simp [Y, Set.indicator_of_notMem (hmem _)] at hω
  have hpos : μ.real {ω | 0 < Y ω} ≤ μ.real (⋃ i, A i) := measureReal_mono hposSub
  have hsecondMoment := sq_integral_le_integral_sq_mul_measureReal_pos hY0 hY
  rw [hEY] at hsecondMoment
  have hmain : S ^ 2 ≤ S * μ.real (⋃ i, A i) := calc
    S ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂μ) * μ.real {ω | 0 < Y ω} := hsecondMoment
    _ ≤ S * μ.real {ω | 0 < Y ω} :=
      mul_le_mul_of_nonneg_right hEY2le measureReal_nonneg
    _ ≤ S * μ.real (⋃ i, A i) := mul_le_mul_of_nonneg_left hpos hS0
  by_cases hS : S = 0
  · rw [hS]
    exact measureReal_nonneg
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    nlinarith

end MathlibExt.Probability.Combinatorics.SecondMomentMethod
