/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.SecondMomentMethod

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Dawson–Sankoff and Hunter bounds for a finite union

For a finite family of measurable events in a probability space, this module proves the
Dawson–Sankoff lower bound from the first two aggregate incidence sums and Hunter's upper bound
from the intersections along an ordered predecessor tree.

## References

* D. A. Dawson and D. Sankoff, *An inequality for probabilities*, Proceedings of the American
  Mathematical Society 18 (1967) (not read; unverified).
* D. Hunter, *An upper bound for the probability of a union*, Journal of Applied Probability 13
  (1976) (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExt.Probability.Combinatorics.UnionBounds

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Dawson–Sankoff lower bound for a finite union.** Let $A_i$, for $i$ in a finite
index type, be measurable events in a probability space. For every positive integer $k$,
$$
\frac{(2k+1)\sum_i \Pr(A_i)-\sum_{i,j}\Pr(A_i\cap A_j)}{k(k+1)}
  \le \Pr\!\left(\bigcup_i A_i\right).
$$
The double sum is over ordered pairs.

Source: derived here. Background: D. A. Dawson and D. Sankoff, *An inequality for probabilities*,
Proceedings of the American Mathematical Society 18 (1967) (not read; unverified). -/
theorem dawsonSankoff_lower_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype ι] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (k : ℕ) (hk : 0 < k) :
    (((2 * k + 1 : ℕ) : ℝ) * ∑ i, μ.real (A i) - ∑ i, ∑ j, μ.real (A i ∩ A j)) /
      ((k : ℝ) * (k + 1 : ℕ)) ≤ μ.real (⋃ i, A i) := by
  classical
  let X := SecondMomentMethod.count A
  let U := ⋃ i, A i
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hX2 : MemLp X 2 μ := SecondMomentMethod.memLp_count A hA
  have hpoint (ω : Ω) :
      (((2 * k + 1 : ℕ) : ℝ) * X ω - X ω ^ 2) ≤
        ((k : ℝ) * (k + 1 : ℕ)) * U.indicator (fun _ => (1 : ℝ)) ω := by
    let m := (Finset.univ.filter fun i => ω ∈ A i).card
    have hXm : X ω = (m : ℝ) := by
      simp [X, SecondMomentMethod.count, m, Set.indicator_apply]
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem hω, hXm]
      have hm : 0 < m := by
        rcases Set.mem_iUnion.mp hω with ⟨i, hi⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hprod : 0 ≤ ((m : ℝ) - (k : ℝ)) * ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
        by_cases hmk : m ≤ k
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hmk))
            (sub_nonpos.mpr (by exact_mod_cast hmk.trans (Nat.le_succ k)))
        · have hkm : k + 1 ≤ m := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hmk)
          exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.le_trans (Nat.le_succ k) hkm))
            (sub_nonneg.mpr (by exact_mod_cast hkm))
      push_cast at hprod ⊢
      nlinarith [hprod]
    · rw [Set.indicator_of_notMem hω]
      have hm : m = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hω (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simp [hXm, hm]
  have hleft : Integrable (fun ω => (((2 * k + 1 : ℕ) : ℝ) * X ω - X ω ^ 2)) μ :=
    ((hX2.integrable one_le_two).const_mul _).sub hX2.integrable_sq
  have hright : Integrable
      (fun ω => ((k : ℝ) * (k + 1 : ℕ)) * U.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hU).const_mul _
  have hmean : (∫ ω, X ω ∂μ) = ∑ i, μ.real (A i) := by
    simpa only [X, SecondMomentMethod.expectedCount] using
      SecondMomentMethod.integral_count (μ := μ) A hA
  have hsquare : (∫ ω, X ω ^ 2 ∂μ) = ∑ i, ∑ j, μ.real (A i ∩ A j) := by
    simpa only [X, Pi.pow_apply] using SecondMomentMethod.integral_count_sq (μ := μ) A hA
  have hint := integral_mono hleft hright hpoint
  rw [integral_sub ((hX2.integrable one_le_two).const_mul _) hX2.integrable_sq,
    integral_const_mul, hmean, hsquare, integral_const_mul] at hint
  have hIU : (∫ ω, U.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real U := by
    simpa [Pi.one_def] using integral_indicator_one (μ := μ) hU
  rw [hIU] at hint
  change _ ≤ μ.real U
  exact (div_le_iff₀ (mul_pos (by exact_mod_cast hk) (by positivity))).2
    (by simpa [mul_comm] using hint)

/-- **Hunter's upper bound for a finite union along a rooted predecessor tree.** Let
$A_0,\ldots,A_n$ be measurable events in a probability space. For every non-root index $i+1$,
choose a predecessor $p(i)<i+1$. Then
$$
\Pr\!\left(\bigcup_{i=0}^n A_i\right)
  \le \sum_{i=0}^n \Pr(A_i)-\sum_{i=0}^{n-1}\Pr(A_{i+1}\cap A_{p(i)}).
$$
For $n=0$, the predecessor family and its sum are empty.

Source: derived here. Background: D. Hunter, *An upper bound for the probability of a union*,
Journal of Applied Probability 13 (1976) (not read; unverified). -/
theorem hunter_upper_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Fin (n + 1) → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (parent : Fin n → Fin (n + 1)) (hparent : ∀ i, parent i < Fin.succ i) :
    μ.real (⋃ i, A i) ≤
      (∑ i, μ.real (A i)) - ∑ i, μ.real (A (Fin.succ i) ∩ A (parent i)) := by
  induction n with
  | zero =>
      rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
      simp
  | succ n ih =>
      let A' : Fin (n + 1) → Set Ω := fun i => A i.castSucc
      have hp_ne_last (i : Fin n) : parent i.castSucc ≠ Fin.last (n + 1) := by
        apply ne_of_lt
        exact (hparent i.castSucc).trans (by simpa using Fin.castSucc_lt_last (Fin.succ i))
      let parent' : Fin n → Fin (n + 1) := fun i => (parent i.castSucc).castPred (hp_ne_last i)
      have hparent' (i : Fin n) : parent' i < Fin.succ i := by
        change (parent i.castSucc).val < i.val + 1
        exact hparent i.castSucc
      have hprev := ih A' (fun i => hA i.castSucc) parent' hparent'
      let U : Set Ω := ⋃ i : Fin (n + 1), A i.castSucc
      let last : Fin (n + 2) := Fin.last (n + 1)
      let q : Fin (n + 2) := parent (Fin.last n)
      have hq_lt : q < last := by
        simpa [q, last] using hparent (Fin.last n)
      have hq_ne : q ≠ Fin.last (n + 1) := ne_of_lt hq_lt
      have hq_subset : A q ⊆ U := by
        intro ω hω
        refine Set.mem_iUnion.mpr ⟨q.castPred hq_ne, ?_⟩
        simpa [U, Fin.castSucc_castPred] using hω
      have hU : MeasurableSet U := MeasurableSet.iUnion fun i => hA i.castSucc
      have hdiff_subset : A last \ U ⊆ A last \ A q := by
        intro ω hω
        exact ⟨hω.1, fun hqω => hω.2 (hq_subset hqω)⟩
      have hdiff_le : μ.real (A last \ U) ≤ μ.real (A last \ A q) :=
        measureReal_mono hdiff_subset
      have hunion := measureReal_add_sdiff (μ := μ) (t := A last) hU
      have hdiff := measureReal_sdiff_add_inter (μ := μ) (s := A last) (hA q)
      have hstep : μ.real (U ∪ A last) ≤
          μ.real U + μ.real (A last) - μ.real (A last ∩ A q) := by
        linarith
      calc
        μ.real (⋃ i, A i) = μ.real (U ∪ A last) := by
          rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
          rfl
        _ ≤ μ.real U + μ.real (A last) - μ.real (A last ∩ A q) := hstep
        _ ≤ ((∑ i : Fin (n + 1), μ.real (A' i)) -
              ∑ i : Fin n, μ.real (A' (Fin.succ i) ∩ A' (parent' i))) +
              μ.real (A last) - μ.real (A last ∩ A q) := by
            linarith
        _ = (∑ i, μ.real (A i)) - ∑ i, μ.real (A (Fin.succ i) ∩ A (parent i)) := by
          have hsumA := Fin.sum_univ_castSucc (fun i : Fin (n + 2) => μ.real (A i))
          have hsumParent := Fin.sum_univ_castSucc
            (fun i : Fin (n + 1) => μ.real (A (Fin.succ i) ∩ A (parent i)))
          rw [hsumA, hsumParent]
          simp only [A', parent', Fin.castSucc_castPred]
          simp [last, q]
          ring

end MathlibExt.Probability.Combinatorics.UnionBounds
