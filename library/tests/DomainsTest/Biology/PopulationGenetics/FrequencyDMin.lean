/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FrequencyDMin

/-!
# Tests for frequency-based ABBA–BABA counts and the trio minimum D score

Concrete instances of `frequency_counts_minimum_d`: the polarized clause on two interior
sites with an ancestral outgroup, the unpolarized clause with a polymorphic outgroup, the
null clause on a four-point drift model whose ABBA and BABA totals differ pointwise but
agree in expectation, and the `(1, 3, 6)` minimum-vs-raw distinction.
-/

open MeasureTheory MathlibExt.Biology.PopulationGenetics.ADMIXTOOLS
open MathlibExt.Biology.PopulationGenetics.FStatistics
open WantedExt.Biology.FrequencyDMin

namespace DomainsTest.Biology.PopulationGenetics.FrequencyDMin

/-- Two-site interior frequencies with an ancestral outgroup. -/
private noncomputable def testFreq : Fin 2 → Fin 4 → ℝ :=
  ![![1 / 4, 1 / 2, 3 / 4, 0], ![1 / 2, 1 / 4, 1 / 2, 0]]

/-- The polarized clause on two interior sites: every trio pair, the `sampleExpect`
sums, ordered D, the minimum value `1 / 10`, and the unpolarized reduction to the
first two totals. -/
private theorem polarized_two_sites :
    trioPair (polarizedTotals testFreq) 0 = ![11 / 32, 9 / 32] ∧
    trioPair (polarizedTotals testFreq) 1 = ![11 / 32, 3 / 32] ∧
    trioPair (polarizedTotals testFreq) 2 = ![9 / 32, 3 / 32] ∧
    (∑ i, sampleExpect abbaPol (testFreq i)) = 11 / 32 ∧
    (∑ i, sampleExpect babaPol (testFreq i)) = 9 / 32 ∧
    (∑ i, sampleExpect abbaPol ![testFreq i 2, testFreq i 0, testFreq i 1,
      testFreq i 3]) = 3 / 32 ∧
    (∀ r : Fin 3, ∃ hPair : 0 < trioPair (polarizedTotals testFreq) r 0 +
        trioPair (polarizedTotals testFreq) r 1,
      0 ≤ orderedD (trioPair (polarizedTotals testFreq) r 0)
        (trioPair (polarizedTotals testFreq) r 1) hPair) ∧
    (∃ h : positivePairSums (polarizedTotals testFreq),
      minimumD (polarizedTotals testFreq) h = 1 / 10) ∧
    unpolarizedTotals testFreq = ![11 / 32, 9 / 32] := by
  have tf00 : testFreq 0 0 = 1 / 4 := rfl
  have tf01 : testFreq 0 1 = 1 / 2 := rfl
  have tf02 : testFreq 0 2 = 3 / 4 := rfl
  have tf03 : testFreq 0 3 = 0 := rfl
  have tf10 : testFreq 1 0 = 1 / 2 := rfl
  have tf11 : testFreq 1 1 = 1 / 4 := rfl
  have tf12 : testFreq 1 2 = 1 / 2 := rfl
  have tf13 : testFreq 1 3 = 0 := rfl
  have m0 : ∀ (a b : ℝ), (![a, b] : Fin 2 → ℝ) 0 = a := fun _ _ => rfl
  have m1 : ∀ (a b : ℝ), (![a, b] : Fin 2 → ℝ) 1 = b := fun _ _ => rfl
  have hq : ∀ i j, testFreq i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl
    · rcases hj with rfl | rfl | rfl | rfl
      · rw [tf00, Set.mem_Icc]; norm_num
      · rw [tf01, Set.mem_Icc]; norm_num
      · rw [tf02, Set.mem_Icc]; norm_num
      · rw [tf03, Set.mem_Icc]; norm_num
    · rcases hj with rfl | rfl | rfl | rfl
      · rw [tf10, Set.mem_Icc]; norm_num
      · rw [tf11, Set.mem_Icc]; norm_num
      · rw [tf12, Set.mem_Icc]; norm_num
      · rw [tf13, Set.mem_Icc]; norm_num
  have hO : ∀ i, testFreq i 3 = 0 := by
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact tf03
    · exact tf13
  have ht0 : (polarizedTotals testFreq) 0 = 11 / 32 := by
    have red : (polarizedTotals testFreq) 0
        = ∑ i, (1 - testFreq i 0) * testFreq i 1 * testFreq i 2 := rfl
    simp only [red, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
    norm_num
  have ht1 : (polarizedTotals testFreq) 1 = 9 / 32 := by
    have red : (polarizedTotals testFreq) 1
        = ∑ i, testFreq i 0 * (1 - testFreq i 1) * testFreq i 2 := rfl
    simp only [red, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
    norm_num
  have ht2 : (polarizedTotals testFreq) 2 = 3 / 32 := by
    have red : (polarizedTotals testFreq) 2
        = ∑ i, testFreq i 0 * testFreq i 1 * (1 - testFreq i 2) := rfl
    simp only [red, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
    norm_num
  have hPos : positivePairSums (polarizedTotals testFreq) := by
    unfold positivePairSums
    rw [ht0, ht1, ht2]
    norm_num
  obtain ⟨htot, htrio, hord, hmin_eq, _⟩ :=
    (frequency_counts_minimum_d 2).1 testFreq hq hO hPos
  have tr0 := htrio 0
  have tr1 := htrio 1
  have tr2 := htrio 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← tr0]
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have rX : (polarizedTotals (fun i j => testFreq i (trioOrder 0 j))) 0
          = ∑ i, (1 - testFreq i 0) * testFreq i 1 * testFreq i 2 := rfl
      simp only [m0, rX, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
    · have rY : (polarizedTotals (fun i j => testFreq i (trioOrder 0 j))) 1
          = ∑ i, testFreq i 0 * (1 - testFreq i 1) * testFreq i 2 := rfl
      simp only [m1, rY, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
  · rw [← tr1]
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have rX : (polarizedTotals (fun i j => testFreq i (trioOrder 1 j))) 0
          = ∑ i, (1 - testFreq i 0) * testFreq i 2 * testFreq i 1 := rfl
      simp only [m0, rX, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
    · have rY : (polarizedTotals (fun i j => testFreq i (trioOrder 1 j))) 1
          = ∑ i, testFreq i 0 * (1 - testFreq i 2) * testFreq i 1 := rfl
      simp only [m1, rY, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
  · rw [← tr2]
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have rX : (polarizedTotals (fun i j => testFreq i (trioOrder 2 j))) 0
          = ∑ i, (1 - testFreq i 1) * testFreq i 2 * testFreq i 0 := rfl
      simp only [m0, rX, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
    · have rY : (polarizedTotals (fun i j => testFreq i (trioOrder 2 j))) 1
          = ∑ i, testFreq i 1 * (1 - testFreq i 2) * testFreq i 0 := rfl
      simp only [m1, rY, Fin.sum_univ_two, tf00, tf01, tf02, tf10, tf11, tf12]
      norm_num
  · have h0 := congrFun htot 0
    have e0 : (![∑ i, sampleExpect abbaPol (testFreq i),
        ∑ i, sampleExpect babaPol (testFreq i),
        ∑ i, sampleExpect abbaPol ![testFreq i 2, testFreq i 0, testFreq i 1,
          testFreq i 3]] : Fin 3 → ℝ) 0
        = ∑ i, sampleExpect abbaPol (testFreq i) := rfl
    rw [ht0, e0] at h0
    exact h0.symm
  · have h1 := congrFun htot 1
    have e1 : (![∑ i, sampleExpect abbaPol (testFreq i),
        ∑ i, sampleExpect babaPol (testFreq i),
        ∑ i, sampleExpect abbaPol ![testFreq i 2, testFreq i 0, testFreq i 1,
          testFreq i 3]] : Fin 3 → ℝ) 1
        = ∑ i, sampleExpect babaPol (testFreq i) := rfl
    rw [ht1, e1] at h1
    exact h1.symm
  · have h2 := congrFun htot 2
    have e2 : (![∑ i, sampleExpect abbaPol (testFreq i),
        ∑ i, sampleExpect babaPol (testFreq i),
        ∑ i, sampleExpect abbaPol ![testFreq i 2, testFreq i 0, testFreq i 1,
          testFreq i 3]] : Fin 3 → ℝ) 2
        = ∑ i, sampleExpect abbaPol ![testFreq i 2, testFreq i 0, testFreq i 1,
          testFreq i 3] := rfl
    rw [ht2, e2] at h2
    exact h2.symm
  · intro r
    obtain ⟨hPair, hnn, _, _⟩ := hord r
    exact ⟨hPair, hnn⟩
  · refine ⟨hPos, ?_⟩
    rw [hmin_eq]
    have s01 : |signedD ((polarizedTotals testFreq) 0) ((polarizedTotals testFreq) 1)
        hPos.1| = 1 / 10 := by
      unfold signedD
      rw [ht0, ht1]
      norm_num
    have s02 : |signedD ((polarizedTotals testFreq) 0) ((polarizedTotals testFreq) 2)
        hPos.2.1| = 4 / 7 := by
      unfold signedD
      rw [ht0, ht2]
      norm_num
    have s12 : |signedD ((polarizedTotals testFreq) 1) ((polarizedTotals testFreq) 2)
        hPos.2.2| = 1 / 2 := by
      unfold signedD
      rw [ht1, ht2]
      norm_num
    rw [s01, s02, s12]
    rw [min_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 4 / 7)]
    rw [min_eq_left (by norm_num : (1 : ℝ) / 10 ≤ 1 / 2)]
  · obtain ⟨_, hred2, _⟩ := (frequency_counts_minimum_d 2).2.1 testFreq hq
    have u_eq := hred2 hO
    rw [u_eq, funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [m0, ht0]
    · simp only [m1, ht1]

/-- Two-site frequencies with a polymorphic outgroup. -/
private noncomputable def polyFreq : Fin 2 → Fin 4 → ℝ :=
  ![![1 / 4, 1 / 2, 3 / 4, 1 / 2], ![1 / 2, 1 / 4, 1 / 2, 1 / 2]]

/-- The unpolarized clause with a polymorphic outgroup: Green/Durand signed D is `1 / 8`,
the negative Patterson ratio, and the ABBA `sampleExpect` sum is `18 / 64`. -/
private theorem unpolarized_polymorphic :
    (∃ h : 0 < (unpolarizedTotals polyFreq) 0 + (unpolarizedTotals polyFreq) 1,
      signedD ((unpolarizedTotals polyFreq) 0) ((unpolarizedTotals polyFreq) 1) h
        = 1 / 8) ∧
    ∑ i, sampleExpect abba (polyFreq i) = 18 / 64 := by
  have pf00 : polyFreq 0 0 = 1 / 4 := rfl
  have pf01 : polyFreq 0 1 = 1 / 2 := rfl
  have pf02 : polyFreq 0 2 = 3 / 4 := rfl
  have pf03 : polyFreq 0 3 = 1 / 2 := rfl
  have pf10 : polyFreq 1 0 = 1 / 2 := rfl
  have pf11 : polyFreq 1 1 = 1 / 4 := rfl
  have pf12 : polyFreq 1 2 = 1 / 2 := rfl
  have pf13 : polyFreq 1 3 = 1 / 2 := rfl
  have hq : ∀ i j, polyFreq i j ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl
    · rcases hj with rfl | rfl | rfl | rfl
      · rw [pf00, Set.mem_Icc]; norm_num
      · rw [pf01, Set.mem_Icc]; norm_num
      · rw [pf02, Set.mem_Icc]; norm_num
      · rw [pf03, Set.mem_Icc]; norm_num
    · rcases hj with rfl | rfl | rfl | rfl
      · rw [pf10, Set.mem_Icc]; norm_num
      · rw [pf11, Set.mem_Icc]; norm_num
      · rw [pf12, Set.mem_Icc]; norm_num
      · rw [pf13, Set.mem_Icc]; norm_num
  have hu0 : (unpolarizedTotals polyFreq) 0 = 18 / 64 := by
    have red : (unpolarizedTotals polyFreq) 0
        = ∑ i, ((1 - polyFreq i 0) * polyFreq i 1 * polyFreq i 2 *
          (1 - polyFreq i 3) +
          polyFreq i 0 * (1 - polyFreq i 1) * (1 - polyFreq i 2) *
            polyFreq i 3) := rfl
    simp only [red, Fin.sum_univ_two, pf00, pf01, pf02, pf03, pf10, pf11, pf12, pf13]
    norm_num
  have hu1 : (unpolarizedTotals polyFreq) 1 = 14 / 64 := by
    have red : (unpolarizedTotals polyFreq) 1
        = ∑ i, (polyFreq i 0 * (1 - polyFreq i 1) * polyFreq i 2 *
          (1 - polyFreq i 3) +
          (1 - polyFreq i 0) * polyFreq i 1 * (1 - polyFreq i 2) *
            polyFreq i 3) := rfl
    simp only [red, Fin.sum_univ_two, pf00, pf01, pf02, pf03, pf10, pf11, pf12, pf13]
    norm_num
  have hPos : 0 < (unpolarizedTotals polyFreq) 0 + (unpolarizedTotals polyFreq) 1 := by
    rw [hu0, hu1]
    norm_num
  obtain ⟨hueq, _, hpatt⟩ := (frequency_counts_minimum_d 2).2.1 polyFreq hq
  have hp := hpatt hPos
  refine ⟨⟨hPos, ?_⟩, ?_⟩
  · rw [hp]
    simp only [Fin.sum_univ_two, pf00, pf01, pf02, pf03, pf10, pf11, pf12, pf13]
    norm_num
  · have h0 := congrFun hueq 0
    have m : (![∑ i, sampleExpect abba (polyFreq i),
        ∑ i, sampleExpect baba (polyFreq i)] : Fin 2 → ℝ) 0
        = ∑ i, sampleExpect abba (polyFreq i) := rfl
    rw [hu0, m] at h0
    exact h0.symm

/-- Uniform probability measure on four points. -/
private noncomputable def unif4 : Measure (Fin 4) := (4⁻¹ : ENNReal) • Measure.count

/-- The counting measure of the full four-point set. -/
private theorem count_univ_four : Measure.count (Set.univ : Set (Fin 4)) = 4 := by
  rw [← Finset.coe_univ, Measure.count_apply_finset]
  simp

/-- The uniform measure on four points is a probability measure. -/
private instance : IsProbabilityMeasure unif4 := by
  refine ⟨?_⟩
  simp only [unif4, smul_apply, smul_eq_mul, count_univ_four]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Integrals against the uniform four-point measure are unweighted averages. -/
private theorem integral_unif4 (g : Fin 4 → ℝ) :
    ∫ ω, g ω ∂unif4 = (g 0 + g 1 + g 2 + g 3) / 4 := by
  have h4 : (4⁻¹ : ENNReal).toReal = 1 / 4 := by norm_num
  simp only [unif4, integral_smul_measure, integral_count, Fin.sum_univ_four, h4,
    smul_eq_mul]
  ring

/-- Every real function on four points is almost everywhere strongly measurable. -/
private theorem aeStronglyMeasurable_all (f : Fin 4 → ℝ) :
    AEStronglyMeasurable f unif4 :=
  (measurable_of_countable f).aestronglyMeasurable

/-- Every real function on four points is square integrable. -/
private theorem memLp_all (f : Fin 4 → ℝ) : MemLp f 2 unif4 :=
  MemLp.of_bound (aeStronglyMeasurable_all f) (∑ i, ‖f i‖)
    (Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_univ x))

/-- Every real function on four points is integrable. -/
private theorem integrable_all (f : Fin 4 → ℝ) : Integrable f unif4 :=
  Integrable.of_bound (aeStronglyMeasurable_all f) (∑ i, ‖f i‖)
    (Filter.Eventually.of_forall fun x =>
      Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_univ x))

/-- A three-edge drift model on four uniform points: P1 and P2 carry disjoint mean-zero
increments, P3 is constant, and the outgroup carries only the constant `-1/2` increment
that cancels the root. -/
private noncomputable def fourModel : DriftModel unif4 (Fin 3) (Fin 4) :=
  { root := fun _ => 1 / 2
    incr := ![![1 / 4, -1 / 4, 0, 0], ![0, 0, 1 / 4, -1 / 4],
      ![-1 / 2, -1 / 2, -1 / 2, -1 / 2]]
    len := ![1 / 32, 1 / 32, 1 / 4]
    weight := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1]]
    memLp_root := memLp_const (1 / 2)
    memLp_incr := fun _ => memLp_all _
    inner_incr := by
      intro e f h
      fin_cases e <;> fin_cases f
      · exact (h rfl).elim
      · change ∫ ω, ((![1 / 4, -1 / 4, 0, 0] : Fin 4 → ℝ) ω) *
            ((![0, 0, 1 / 4, -1 / 4] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![1 / 4, -1 / 4, 0, 0] : Fin 4 → ℝ) ω) *
            ((![-1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![0, 0, 1 / 4, -1 / 4] : Fin 4 → ℝ) ω) *
            ((![1 / 4, -1 / 4, 0, 0] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · exact (h rfl).elim
      · change ∫ ω, ((![0, 0, 1 / 4, -1 / 4] : Fin 4 → ℝ) ω) *
            ((![-1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![-1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ω) *
            ((![1 / 4, -1 / 4, 0, 0] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![-1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ω) *
            ((![0, 0, 1 / 4, -1 / 4] : Fin 4 → ℝ) ω) ∂unif4 = 0
        rw [integral_unif4]
        norm_num
      · exact (h rfl).elim
    sq_incr := by
      intro e
      fin_cases e
      · change ∫ ω, ((![1 / 4, -1 / 4, 0, 0] : Fin 4 → ℝ) ω) ^ 2 ∂unif4 = 1 / 32
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![0, 0, 1 / 4, -1 / 4] : Fin 4 → ℝ) ω) ^ 2 ∂unif4 = 1 / 32
        rw [integral_unif4]
        norm_num
      · change ∫ ω, ((![-1 / 2, -1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ω) ^ 2
            ∂unif4 = 1 / 4
        rw [integral_unif4]
        norm_num }

/-- The root of the four-point model. -/
private theorem fourModel_root : ∀ ω, fourModel.root ω = 1 / 2 := fun _ => rfl

/-- The increments of the four-point model. -/
private theorem fourModel_incr (e : Fin 3) (ω : Fin 4) :
    fourModel.incr e ω = (![![1 / 4, -1 / 4, 0, 0], ![0, 0, 1 / 4, -1 / 4],
      ![-1 / 2, -1 / 2, -1 / 2, -1 / 2]] : Fin 3 → Fin 4 → ℝ) e ω := rfl

/-- The weights of the four-point model. -/
private theorem fourModel_weight (X : Fin 4) (e : Fin 3) :
    fourModel.weight X e = (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0],
      ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) X e := rfl

/-- The frequencies of the four-point model. -/
private theorem fourModel_freq (X : Fin 4) (ω : Fin 4) :
    fourModel.freq X ω = (![![3 / 4, 1 / 4, 1 / 2, 1 / 2],
      ![1 / 2, 1 / 2, 3 / 4, 1 / 4], ![1 / 2, 1 / 2, 1 / 2, 1 / 2],
      ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) X ω := by
  simp only [DriftModel.freq, fourModel_root, fourModel_weight, fourModel_incr]
  fin_cases X <;> fin_cases ω <;> rw [Fin.sum_univ_three] <;> norm_num

/-- One site evolving under the four-point model. -/
private noncomputable def fourModels :
    Fin 1 → DriftModel unif4 (Fin 3) (Fin 4) := fun _ => fourModel

/-- The null clause on the four-point model: expected polarized ABBA and BABA counts agree,
while the pointwise totals differ at some point. -/
private theorem null_four_points :
    (∫ ω, (polarizedTotals (fun i j => (fourModels i).freq j ω)) 0 ∂unif4) =
      ∫ ω, (polarizedTotals (fun i j => (fourModels i).freq j ω)) 1 ∂unif4 ∧
    ∃ ω, (polarizedTotals (fun i j => (fourModels i).freq j ω)) 0 ≠
      (polarizedTotals (fun i j => (fourModels i).freq j ω)) 1 := by
  have hFreq : ∀ i j ω, (fourModels i).freq j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j ω
    have e : (fourModels i).freq j ω =
        (![![3 / 4, 1 / 4, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 3 / 4, 1 / 4],
          ![1 / 2, 1 / 2, 1 / 2, 1 / 2], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) j ω :=
      fourModel_freq j ω
    rw [e]
    fin_cases j <;> fin_cases ω <;> rw [Set.mem_Icc] <;> norm_num
  have hO : ∀ i ω, (fourModels i).freq 3 ω = 0 := by
    intro i ω
    have e : (fourModels i).freq 3 ω =
        (![![3 / 4, 1 / 4, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 3 / 4, 1 / 4],
          ![1 / 2, 1 / 2, 1 / 2, 1 / 2], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) 3 ω :=
      fourModel_freq 3 ω
    rw [e]
    fin_cases ω <;> norm_num
  have hDisjoint : ∀ i e, ((fourModels i).weight 0 e - (fourModels i).weight 1 e) *
      ((fourModels i).weight 2 e - (fourModels i).weight 3 e) = 0 := by
    intro i e
    have w : ∀ X e, (fourModels i).weight X e =
        (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) X e :=
      fun _ _ => rfl
    simp only [w]
    fin_cases e <;> norm_num
  have hAbba : ∀ i, Integrable
      (fun ω => sampleExpect abba (fun j => (fourModels i).freq j ω)) unif4 :=
    fun _ => integrable_all _
  have hBaba : ∀ i, Integrable
      (fun ω => sampleExpect baba (fun j => (fourModels i).freq j ω)) unif4 :=
    fun _ => integrable_all _
  refine ⟨?_, ?_⟩
  · exact (frequency_counts_minimum_d 1).2.2.1 (Fin 4) (Fin 3) unif4 fourModels
      hFreq hO hDisjoint hAbba hBaba
  · refine ⟨0, ?_⟩
    have red0 : (polarizedTotals (fun i j => (fourModels i).freq j 0)) 0
        = ∑ i, (1 - (fourModels i).freq 0 0) * (fourModels i).freq 1 0 *
          (fourModels i).freq 2 0 := rfl
    have red1 : (polarizedTotals (fun i j => (fourModels i).freq j 0)) 1
        = ∑ i, (fourModels i).freq 0 0 * (1 - (fourModels i).freq 1 0) *
          (fourModels i).freq 2 0 := rfl
    simp only [red0, red1, Fin.sum_univ_one]
    have f00 : (fourModels 0).freq 0 0 = 3 / 4 := fourModel_freq 0 0
    have f10 : (fourModels 0).freq 1 0 = 1 / 2 := fourModel_freq 1 0
    have f20 : (fourModels 0).freq 2 0 = 1 / 2 := fourModel_freq 2 0
    rw [f00, f10, f20]
    norm_num

/-- The `(1, 3, 6)` totals separate the trio minimum from raw numerators: the minimum is
below the `(0, 1)`-pair score while `|1 - 3|` is the smallest raw gap. -/
private theorem example_minimum_vs_raw :
    ∃ h : positivePairSums (![1, 3, 6] : Fin 3 → ℝ),
      minimumD ![1, 3, 6] h < |(1 : ℝ) - 3| / (1 + 3) ∧
      |(1 : ℝ) - 3| < |(3 : ℝ) - 6| ∧ |(1 : ℝ) - 3| < |(1 : ℝ) - 6| := by
  obtain ⟨hEx, hmin, h1, h2, h3, h4⟩ := (frequency_counts_minimum_d 2).2.2.2
  refine ⟨hEx, ?_, h1, h2⟩
  rw [hmin, h3]
  exact h4

end DomainsTest.Biology.PopulationGenetics.FrequencyDMin
