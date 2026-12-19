/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernsteinProcess
public import MathlibExt.Probability.Statistics.Sequential.SubExponentialBoundary
import Mathlib.Tactic

/-!
# An empirical Bernstein confidence sequence for the running conditional mean
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace MathlibExt.Probability.Statistics

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {X P : ℕ → Ω → ℝ} {a b α : ℝ} {u : ℝ → ℝ}

private noncomputable def centeredPath (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range t, (X i ω - (μ[X i | ℱ i]) ω)

private def squarePath (X P : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range t, (X i ω - P i ω) ^ 2

omit [IsProbabilityMeasure μ] in
private theorem paths_adapted
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hP : ∀ i, StronglyMeasurable[ℱ i] (P i)) :
    StronglyAdapted ℱ (centeredPath μ ℱ X) ∧ StronglyAdapted ℱ (squarePath X P) := by
  constructor <;> intro n
  · apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact ((hX i).mono (ℱ.mono h)).sub (stronglyMeasurable_condExp.mono (ℱ.mono h.le))
  · apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    exact (((hX i).mono (ℱ.mono h)).sub ((hP i).mono (ℱ.mono h.le))).pow _

private theorem empiricalBernstein_crossing (hab : a < b)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc a b)
    (hu : IsSubExponentialBoundary μ ℱ (b - a) α u) :
    μ.real {ω | ∃ t : ℕ, 0 < t ∧ u (squarePath X P t ω) ≤ centeredPath μ ℱ X t ω} ≤ α := by
  obtain ⟨hS, hV⟩ := paths_adapted (μ := μ) hX hP
  apply hu.2 _ _ hS hV (by ext; simp [centeredPath]) (by ext; simp [squarePath])
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro l hl hlc
  refine ⟨_, empiricalBernstein_supermartingale μ hab hl hlc hX hP hXb hPb,
    fun _ _ => (Real.exp_pos _).le, ?_, fun _ => Eventually.of_forall fun _ => le_rfl⟩
  simp

/-- **Empirical Bernstein confidence sequence for the running conditional mean.**
On a filtered probability space let $X_i$ be observed at time $i+1$, with forecast $P_i$
known at time $i$, for $i=0,1,\ldots$. Both take values almost surely in $[a,b]$, with $a<b$.
Let $m_i$ be the conditional mean of $X_i$ given the information at time $i$, and set
$V_t=\sum_{i<t}(X_i-P_i)^2$. For a measurable sub-exponential uniform upper boundary $u$
of scale $b-a$ and crossing probability at most $\alpha$, with probability at least $1-2\alpha$,
$|\sum_{i<t}(X_i-m_i)/t|<u(V_t)/t$ simultaneously for every integer $t\geq1$.
This is the positive-width, measurable-boundary form on a fixed filtered probability space;
the target is the running average conditional mean, which need not be constant.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§4.1, Theorem 4, (4.1), p. 1069. -/
theorem empiricalBernstein_confidenceSequence (hab : a < b)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc a b)
    (hu : IsSubExponentialBoundary μ ℱ (b - a) α u) :
    1 - 2 * α ≤ μ.real {ω | ∀ t : ℕ, 0 < t →
      |(∑ i ∈ Finset.range t, (X i ω - (μ[X i | ℱ i]) ω)) / (t : ℝ)| <
        u (∑ i ∈ Finset.range t, (X i ω - P i ω) ^ 2) / (t : ℝ)} := by
  let S := centeredPath μ ℱ X
  let V := squarePath X P
  let A : Set Ω := {ω | ∃ t : ℕ, 0 < t ∧ u (V t ω) ≤ S t ω}
  let B : Set Ω := {ω | ∃ t : ℕ, 0 < t ∧ u (V t ω) ≤ -S t ω}
  have hA : μ.real A ≤ α := empiricalBernstein_crossing hab hX hP hXb hPb hu
  have hnX i : ∀ᵐ ω ∂μ, (-X i) ω ∈ Set.Icc (-b) (-a) := by
    filter_upwards [hXb i] with ω h using ⟨neg_le_neg h.2, neg_le_neg h.1⟩
  have hnP i : ∀ᵐ ω ∂μ, (-P i) ω ∈ Set.Icc (-b) (-a) := by
    filter_upwards [hPb i] with ω h using ⟨neg_le_neg h.2, neg_le_neg h.1⟩
  have hB' := empiricalBernstein_crossing (neg_lt_neg hab) (fun i => (hX i).neg)
    (fun i => (hP i).neg) hnX hnP (by simpa only [neg_sub_neg] using hu)
  have hB : μ.real B ≤ α := by
    apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hB'
    filter_upwards [ae_all_iff.mpr (fun i => condExp_neg (μ := μ) (X i) (ℱ i))] with ω hω
    rintro ⟨t, ht, hb⟩
    refine ⟨t, ht, ?_⟩
    have hneg : centeredPath μ ℱ (fun i => -X i) t ω = -S t ω := by
      simp only [centeredPath, S, ← Finset.sum_neg_distrib, hω, Pi.neg_apply, neg_sub_neg,
        neg_sub]
    have hsquare : squarePath (fun i => -X i) (fun i => -P i) t ω = V t ω := by
      dsimp [V, squarePath]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simpa only [hneg, hsquare] using hb
  obtain ⟨hS, hV⟩ := paths_adapted (μ := μ) hX hP
  have hmeas (sign : ℝ → ℝ) (hsign : Measurable sign) :
      MeasurableSet {ω | ∃ t : ℕ, 0 < t ∧ u (V t ω) ≤ sign (S t ω)} := by
    rw [show {ω | ∃ t : ℕ, 0 < t ∧ u (V t ω) ≤ sign (S t ω)} =
        ⋃ t : ℕ, {ω | 0 < t ∧ u (V t ω) ≤ sign (S t ω)} by ext; simp]
    apply MeasurableSet.iUnion
    intro t
    by_cases ht : 0 < t
    · simpa only [ht, true_and, V, S, Function.comp_apply] using measurableSet_le
        (hu.1.comp ((hV t).mono (ℱ.le t)).measurable)
        (hsign.comp ((hS t).mono (ℱ.le t)).measurable)
    · simp [ht]
  have hcover : {ω | ∀ t : ℕ, 0 < t → |S t ω / (t : ℝ)| < u (V t ω) / (t : ℝ)} =
      (A ∪ B)ᶜ := by
    ext ω
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
      not_or, not_exists, not_and, not_le]
    constructor
    · intro h
      have h' (t : ℕ) (ht : 0 < t) : |S t ω| < u (V t ω) := by
        have htr : (0 : ℝ) < t := by exact_mod_cast ht
        simpa only [abs_div, abs_of_pos htr, div_lt_div_iff_of_pos_right htr] using h t ht
      exact ⟨fun t ht => (le_abs_self _).trans_lt (h' t ht),
        fun t ht => (neg_le_abs _).trans_lt (h' t ht)⟩
    · rintro ⟨hpos, hneg⟩ t ht
      have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      rw [abs_div, abs_of_pos ht', div_lt_div_iff_of_pos_right ht', abs_lt]
      exact ⟨by linarith [hneg t ht], hpos t ht⟩
  change 1 - 2 * α ≤ μ.real {ω | ∀ t : ℕ, 0 < t → |S t ω / (t : ℝ)| < u (V t ω) / t}
  have hAB : MeasurableSet (A ∪ B) := (hmeas id measurable_id).union (hmeas _ measurable_neg)
  rw [hcover, probReal_compl_eq_one_sub hAB]
  linarith [measureReal_union_le (μ := μ) A B]

end MathlibExt.Probability.Statistics
