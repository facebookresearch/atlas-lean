/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.HoeffdingBounded

/-!
# Means of the first rewards of each arm

How far can the mean of the first rewards of an arm be from the mean of the arm, at once for every
arm and every positive number of rewards? At most $\sqrt{2 \log n / s}$ after $s$ rewards, for
every $1 \le s < n$, on an event whose complement has measure at most $2|\iota|/n^3$.

**Setting.** A finite type $\iota$ of arms; the rewards of arm $i$ form a sequence of measurable
random variables with values in $[0, 1]$, independent, each of mean $\mu_i$.

* `exists_event_means_near`: for every $n$, a measurable event $G$ on which every mean of the first
  $s$ rewards of an arm, $1 \le s < n$, is within $\sqrt{2 \log n / s}$ of the mean of the arm, with
  $P(G^c) \le 2|\iota|/n^3$.

**Reading.** For $1 \le s < n$, the distance $\sqrt{2 \log n / s}$ is the bonus after $s$ rewards of
an arm in the index of UCB with the horizon $n$.

## References

* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58 (1963).
* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time Analysis of the Multiarmed Bandit Problem*,
  Machine Learning 47 (2002).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {X : ι → ℕ → Ω → ℝ}

-- For one arm and one number `s` of rewards, the mean of the first `s` rewards is more than
-- `√(2 log n / s)` away from the mean of the arm with probability at most `2 / n⁴`.
private theorem measureReal_far_le [IsProbabilityMeasure P] (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : ι → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (i : ι) {s n : ℕ} (hs : 1 ≤ s)
    (hsn : s < n) :
    P.real {ω | √(2 * Real.log n / s) < |(∑ k ∈ range s, X i k ω) / s - μ i|} ≤
      2 / (n : ℝ) ^ 4 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set r := √(2 * Real.log n / s) with hr
  -- Hoeffding's inequality for the first `s` rewards of the arm, at distance `r`.
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (μ := P) (Z := fun k : Fin s ↦ X i k) ((hind i).precomp Fin.val_injective)
    (fun k ↦ (hXm i k).aemeasurable) (a := 0) (b := 1)
    (fun k ↦ ae_of_all _ fun ω ↦ hX01 i k ω) (t := r) (Real.sqrt_nonneg _)
  -- Its event contains ours, written with sums over `Fin s`.
  have havg : ∀ ω, (1 / s : ℝ) * ∑ k : Fin s, X i k ω = (∑ k ∈ range s, X i k ω) / s :=
    fun ω ↦ by rw [Fin.sum_univ_eq_sum_range (fun k ↦ X i k ω) s, one_div_mul_eq_div]
  have hmean : (1 / s : ℝ) * ∑ k : Fin s, P[X i k] = μ i := by
    rw [Finset.sum_congr rfl fun (k : Fin s) _ ↦ hμ i k, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsub : {ω | r < |(∑ k ∈ range s, X i k ω) / s - μ i|} ⊆
      {ω | r ≤ |(1 / s : ℝ) * ∑ k : Fin s, X i k ω - (1 / s : ℝ) * ∑ k : Fin s, P[X i k]|} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, havg, hmean] at hω ⊢
      exact hω.le
  -- The exponent is `-4 log n`.
  have hexp : Real.exp (-2 * s * r ^ 2 / (1 - 0) ^ 2) = 1 / (n : ℝ) ^ 4 := by
    have hr2 : r ^ 2 = 2 * Real.log n / s := Real.sq_sqrt (by positivity)
    have e : -2 * (s : ℝ) * r ^ 2 / (1 - 0) ^ 2 = -Real.log ((n : ℝ) ^ 4) := by
      rw [hr2, Real.log_pow]
      field_simp
      push_cast
      ring
    rw [e, Real.exp_neg, Real.exp_log (by positivity), one_div]
  calc P.real {ω | r < |(∑ k ∈ range s, X i k ω) / s - μ i|}
      ≤ P.real {ω | r ≤ |(1 / s : ℝ) * ∑ k : Fin s, X i k ω -
          (1 / s : ℝ) * ∑ k : Fin s, P[X i k]|} := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ 2 * (1 / (n : ℝ) ^ 4) := by rwa [hexp] at hH
    _ = 2 / (n : ℝ) ^ 4 := by ring

/-- **For a finite set of arms whose rewards $X_{i,0}, X_{i,1}, \dots$ have values in $[0, 1]$, are
measurable, are independent for each arm $i$ and have the same mean $\mu_i$, and for every natural
number $n$, there is a measurable event $G$ on which, for every arm $i$ and every $1 \le s < n$, the
mean of the first $s$ rewards of $i$ is within $\sqrt{2 \log n / s}$ of $\mu_i$, and whose
complement has measure at most $2|\iota|/n^3$.** Let $\iota$ be a finite type of arms and $P$ a
measure. For each arm $i$, let $X_{i,0}, X_{i,1}, \dots$ be measurable real random variables with
values in $[0, 1]$, independent under $P$, each of mean $\mu_i$; the rewards of different arms need
not be independent. Let $n$ be a natural number. Then there is a measurable event $G$ such that:

1. on $G$, for every arm $i$ and every $1 \le s < n$,
   $$\Big| \frac{1}{s} \sum_{k < s} X_{i,k} - \mu_i \Big| \le \sqrt{\frac{2 \log n}{s}};$$
2. $P(G^c) \le 2|\iota|/n^3$,

with the natural logarithm and $x / 0 = 0$. For $n \le 1$ there is no such $s$; at $n = 0$, and with
no arm, item 2 says that $P(G^c) = 0$.

Source: Hoeffding's inequality from W. Hoeffding, *Probability Inequalities for Sums of Bounded
Random Variables*, Journal of the American Statistical Association 58 (1963), with a union bound
over the arms and the numbers of rewards, as in the analysis of UCB1 by P. Auer, N. Cesa-Bianchi and
P. Fischer, *Finite-time Analysis of the Multiarmed Bandit Problem*, Machine Learning 47 (2002), in
substance. Derived here: this form with the index $\sqrt{2 \log n / s}$. -/
theorem exists_event_means_near [Fintype ι] (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : ι → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n : ℕ) :
    ∃ G : Set Ω, MeasurableSet G ∧
      (∀ ω ∈ G, ∀ i s, 1 ≤ s → s < n →
        |(∑ k ∈ range s, X i k ω) / s - μ i| ≤ √(2 * Real.log n / s)) ∧
      P.real Gᶜ ≤ 2 * Fintype.card ι / (n : ℝ) ^ 3 := by
  -- The event where every mean of first rewards is near the mean of its arm.
  set G : Set Ω := ⋂ i, ⋂ s ∈ Ico 1 n,
    {ω | |(∑ k ∈ range s, X i k ω) / s - μ i| ≤ √(2 * Real.log n / s)} with hG
  have hGm : MeasurableSet G := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.biInter (Ico 1 n).countable_toSet
      fun s _ ↦ measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp
      (((Finset.measurable_sum _ fun k _ ↦ hXm i k).div_const _).sub_const _)
  have hGnear : ∀ ω ∈ G, ∀ i s, 1 ≤ s → s < n →
      |(∑ k ∈ range s, X i k ω) / s - μ i| ≤ √(2 * Real.log n / s) := by
    intro ω hω i s hs hsn
    simp only [hG, Set.mem_iInter, Set.mem_ofPred_eq] at hω
    exact hω i s (Finset.mem_Ico.2 ⟨hs, hsn⟩)
  refine ⟨G, hGm, hGnear, ?_⟩
  -- Without arms, the event is everything.
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : Gᶜ = ∅ := by
      rw [Set.compl_empty_iff, hG]
      exact Set.iInter_of_empty _
    rw [this, measureReal_empty]
    positivity
  have : IsProbabilityMeasure P := (hind i₀).isProbabilityMeasure
  -- Union bound over the arms and the numbers of rewards.
  have hcover : Gᶜ ⊆ ⋃ p ∈ (univ : Finset ι) ×ˢ Ico 1 n,
      {ω | √(2 * Real.log n / p.2) < |(∑ k ∈ range p.2, X p.1 k ω) / p.2 - μ p.1|} := by
    intro ω hω
    simp only [hG, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall,
      not_le] at hω
    obtain ⟨i, s, hs, hfar⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact ⟨(i, s), hs, hfar⟩
  have hsum : P.real Gᶜ ≤ ∑ p ∈ (univ : Finset ι) ×ˢ Ico 1 n, 2 / (n : ℝ) ^ 4 :=
    (measureReal_mono hcover (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_Ico] at hp
        exact measureReal_far_le hXm hX01 hind hμ p.1 hp.2.1 hp.2.2))
  rw [sum_const, Finset.card_product, card_univ, Nat.card_Ico, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  -- `|ι| (n - 1) · 2 / n⁴ ≤ 2 |ι| / n³`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc ((Fintype.card ι * (n - 1) : ℕ) : ℝ) * (2 / (n : ℝ) ^ 4)
      ≤ (Fintype.card ι * n : ℝ) * (2 / (n : ℝ) ^ 4) := by
        push_cast
        gcongr
    _ = 2 * Fintype.card ι / (n : ℝ) ^ 3 := by
        field_simp

end Cslib.MachineLearning.Bandit
