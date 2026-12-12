/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.GravityInvasion

/-! # Tests for the gravity-type invasion partial likelihood

Concrete two-location instance exercising baseline cancellation, probability
normalization, log-likelihood equality, estimate equivalence, connectivity
exponents and the distance-kernel antitonicity, and a non-degenerate
three-location instance with unit population and connectivity exponents,
`ε = 1 / 2` and populations two, three and four, checking computed invasion
weights and onset probabilities, baseline independence and domain membership
with mobility weights, and the theorem with distance weights.

Source: V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen,
B. T. Grenfell and C. Viboud, "Human mobility and the spatial transmission of influenza
in the United States", PLoS Computational Biology 13 (2017), e1005382, Materials and Methods,
"Semi-parametric mechanistic model of the infectious process",
https://doi.org/10.1371/journal.pcbi.1005382.
-/

namespace DomainsTest.Biology.GravityInvasion

open WantedExt.Biology.GravityInvasionWanted
open MathlibExt.Probability.Statistics.CoxPartialLikelihood

/-- Onset times for the two-location test: location 0 at time 0, location 1 at time 1. -/
def tTest : Fin 2 → ℝ := fun i => (i.val : ℝ)

/-- Unit populations for the two-location test. -/
def popTest : Fin 2 → ℝ := fun _ => 1

/-- Connection weights for the two-location test: zero self-weight, unit cross-weight. -/
def dTest : Fin 2 → Fin 2 → ℝ := fun i k => if i = k then 0 else 1

/-- Parameters for the two-location test: zero mu, unit gamma, zero epsilon, unit rho. -/
def θTest : Parameters := ⟨0, 1, 0, 1⟩

/-- Constant baseline two for the two-location test. -/
def baselineTest : ℝ → ℝ := fun _ => 2

theorem htTest : Function.Injective tTest := by
  intro a b h
  simp only [tTest] at h
  have : a.val = b.val := by exact_mod_cast h
  exact Fin.ext this

theorem hpopTest : ∀ k, 0 < popTest k := fun _ => by
  simp only [popTest, zero_lt_one]

theorem hdTest : ∀ i k, i ≠ k → 0 < dTest i k := by
  intro i k hik
  simp [dTest, hik]

theorem hbaseTest : ∀ s, 0 < baselineTest s := fun _ => by
  simp only [baselineTest, zero_lt_two]

theorem hepsTest : θTest.epsilon ∈ Set.Icc 0 1 := by
  simp only [θTest, Set.mem_Icc]
  constructor <;> norm_num

theorem hrhoTest : 0 ≤ θTest.rho := by
  simp only [θTest, zero_le_one]

/-- Gravity normalizations are positive on the two-location test. -/
theorem hnormTest : ∀ k, 0 < (∑ l with l ≠ k,
    dTest k l ^ connectivityExponent true θTest.gamma) ^ θTest.epsilon := by
  intro k
  have he : θTest.epsilon = 0 := rfl
  rw [he, Real.rpow_zero]
  exact zero_lt_one

/-- Total risk-set hazard is positive at event zero on the two-location test. -/
theorem hposTest0 : 0 < ∑ k ∈ riskSet tTest 0,
    intensity tTest popTest dTest true θTest baselineTest 0 k := by
  apply Finset.sum_pos
  · intro k hk
    have hmem : tTest 0 ≤ tTest k := by
      simpa [riskSet] using hk
    have hnum : 0 ≤ ∑ i with tTest i < tTest 0,
        dTest i k ^ connectivityExponent true θTest.gamma := by
      apply Finset.sum_nonneg
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hik : i ≠ k := by
        intro h
        subst h
        have : tTest i < tTest i := lt_of_lt_of_le hi hmem
        exact lt_irrefl _ this
      exact le_of_lt (Real.rpow_pos_of_pos (hdTest i k hik) _)
    have hfrac : 0 ≤ popTest k ^ θTest.mu *
        (∑ i with tTest i < tTest 0,
          dTest i k ^ connectivityExponent true θTest.gamma) /
          (∑ l with l ≠ k, dTest k l ^ connectivityExponent true θTest.gamma) ^
            θTest.epsilon :=
      div_nonneg
        (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hpopTest k) _)) hnum)
        (le_of_lt (hnormTest k))
    have hw : 0 < invasionWeight tTest popTest dTest true θTest 0 k := by
      have hrho : (0 : ℝ) < θTest.rho := by simp only [θTest, zero_lt_one]
      unfold invasionWeight
      exact add_pos_of_nonneg_of_pos hfrac hrho
    unfold intensity
    exact mul_pos (hbaseTest _) hw
  · exact riskSet_nonempty tTest 0

/-- Probability normalization at event zero on the two-location test. -/
theorem testNormalizeZero :
    (∀ k ∈ riskSet tTest 0,
      onsetProbability tTest popTest dTest true θTest baselineTest 0 k ∈ Set.Icc 0 1) ∧
    (∑ k ∈ riskSet tTest 0,
      onsetProbability tTest popTest dTest true θTest baselineTest 0 k) = 1 := by
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact h.2.1 0 hnormTest hposTest0

/-- Baseline cancellation on the two-location test at event zero. -/
theorem testCancelZero : ∀ k : Fin 2, k ∈ riskSet tTest 0 →
    onsetProbability tTest popTest dTest true θTest baselineTest 0 k =
      invasionWeight tTest popTest dTest true θTest 0 k /
        ∑ l ∈ riskSet tTest 0, invasionWeight tTest popTest dTest true θTest 0 l := by
  intro k hk
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact h.1 0 k hk

/-- Log-likelihood equality on the two-location test. -/
theorem testLogEq :
    logPartialLikelihood tTest popTest dTest true baselineTest θTest =
      baselineFreeLogLikelihood tTest popTest dTest true θTest := by
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact h.2.2.1

/-- Estimate equivalence on the two-location test. -/
theorem testEstimate (estimate : Parameters) :
    IsEstimate tTest popTest dTest true baselineTest estimate ↔
      estimate ∈ parameterDomain tTest popTest dTest true ∧
        IsMaxOn (baselineFreeLogLikelihood tTest popTest dTest true)
          (parameterDomain tTest popTest dTest true) estimate := by
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact h.2.2.2.1 estimate

/-- Connectivity exponents on the two-location test parameters. -/
theorem testExponents :
    connectivityExponent false θTest.gamma = θTest.gamma ∧
      connectivityExponent true θTest.gamma = -θTest.gamma := by
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Distance-kernel antitonicity on the two-location test parameters. -/
theorem testAntitone :
    AntitoneOn (fun x : ℝ => x ^ connectivityExponent true θTest.gamma) (Set.Ioi 0) := by
  have h := partialLikelihood_baseline_free 2 tTest popTest dTest true θTest baselineTest
    htTest hpopTest hdTest hbaseTest hepsTest hrhoTest
  exact h.2.2.2.2.2.2 (by simp only [θTest, zero_lt_one])

/-! ## Non-degenerate three-location instance -/

/-- Onset times for the three-location test: location `i` at time `i`. -/
def t3 : Fin 3 → ℝ := fun i => (i.val : ℝ)

/-- Populations for the three-location test: two, three and four. -/
def pop3 : Fin 3 → ℝ := fun i => (i.val : ℝ) + 2

/-- Connection weights for the three-location test: zero self-weight, weight two otherwise. -/
def d3 : Fin 3 → Fin 3 → ℝ := fun i k => if i = k then 0 else 2

/-- Non-degenerate parameters: unit population and connectivity exponents, `ε = 1 / 2`
and unit external seeding. -/
noncomputable def θ3 : Parameters := ⟨1, 1, 1 / 2, 1⟩

/-- Constant baseline two for the three-location test. -/
def baselineA : ℝ → ℝ := fun _ => 2

/-- Constant baseline seven for the three-location test. -/
def baselineB : ℝ → ℝ := fun _ => 7

theorem ht3 : Function.Injective t3 := by
  intro a b h
  simp only [t3] at h
  have : a.val = b.val := by exact_mod_cast h
  exact Fin.ext this

theorem hpop3 : ∀ k, 0 < pop3 k := by
  intro k
  simp only [pop3]
  positivity

theorem hd3 : ∀ i k, i ≠ k → 0 < d3 i k := by
  intro i k hik
  simp [d3, hik]

theorem hbaseA : ∀ s, 0 < baselineA s := by
  intro s
  simp only [baselineA]
  norm_num

theorem hbaseB : ∀ s, 0 < baselineB s := by
  intro s
  simp only [baselineB]
  norm_num

theorem heps3 : θ3.epsilon ∈ Set.Icc 0 1 := by
  simp only [θ3, Set.mem_Icc]
  constructor <;> norm_num

theorem hrho3 : 0 ≤ θ3.rho := by
  simp only [θ3, zero_le_one]

/-- The normalization exponent evaluates on the three-location normalizations. -/
theorem hpowEps : (4 : ℝ) ^ θ3.epsilon = 2 := by
  have hε : θ3.epsilon = 1 / 2 := rfl
  rw [hε, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 from by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Gravity normalizations sum to four on the three-location test with mobility weights. -/
theorem hnormFalse : ∀ k : Fin 3, (∑ l with l ≠ k, d3 k l ^ (1 : ℝ)) = 4 := by
  intro k
  have hfn : ∀ l ∈ Finset.filter (fun l => l ≠ k) Finset.univ, d3 k l ^ (1 : ℝ) = 2 := by
    intro l hl
    have hlk : k ≠ l := Ne.symm (Finset.mem_filter.mp hl).2
    simp [d3, hlk, Real.rpow_one]
  have hcard : (Finset.filter (fun l => l ≠ k) Finset.univ).card = 2 := by
    fin_cases k <;> decide
  rw [Finset.sum_congr rfl hfn, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- At event one the infected-set sum has the single term from location zero. -/
theorem hnumFalse1 : ∀ k : Fin 3, k ∈ riskSet t3 1 →
    (∑ i with t3 i < t3 1, d3 i k ^ (1 : ℝ)) = 2 := by
  intro k hk
  have hk0 : (0 : Fin 3) ≠ k := by
    rintro rfl
    norm_num [riskSet, t3] at hk
  rw [Finset.sum_filter, Fin.sum_univ_three,
    ite_eq_left (by simp [t3] : t3 0 < t3 1),
    ite_eq_right (by simp [t3] : ¬ t3 1 < t3 1),
    ite_eq_right (by simp [t3] : ¬ t3 2 < t3 1)]
  simp [d3, hk0, Real.rpow_one]

/-- At event zero the infected-set sum is empty. -/
theorem hnumFalse0 : (∑ i with t3 i < t3 0, d3 i 0 ^ (1 : ℝ)) = 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_three,
    ite_eq_right (by simp [t3] : ¬ t3 0 < t3 0),
    ite_eq_right (by simp [t3] : ¬ t3 1 < t3 0),
    ite_eq_right (by simp [t3] : ¬ t3 2 < t3 0)]
  norm_num

/-- At event two the infected-set sum has the terms from locations zero and one. -/
theorem hnumFalse2 : (∑ i with t3 i < t3 2, d3 i 2 ^ (1 : ℝ)) = 4 := by
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  have t02 : d3 0 2 ^ (1 : ℝ) = 2 := by simp [d3, e02, Real.rpow_one]
  have t12 : d3 1 2 ^ (1 : ℝ) = 2 := by simp [d3, e12, Real.rpow_one]
  rw [Finset.sum_filter, Fin.sum_univ_three,
    ite_eq_left (by simp [t3] : t3 0 < t3 2),
    ite_eq_left (by simp [t3] : t3 1 < t3 2),
    ite_eq_right (by simp [t3] : ¬ t3 2 < t3 2),
    t02, t12]
  norm_num

/-- Invasion weight of location zero at event zero with mobility weights. -/
theorem wFalse00 : invasionWeight t3 pop3 d3 false θ3 0 0 = 1 := by
  have hμ : θ3.mu = 1 := rfl
  have hρ : θ3.rho = 1 := rfl
  have hconn : connectivityExponent false θ3.gamma = 1 := rfl
  have hpop : pop3 0 = 2 := by norm_num [pop3]
  have hnum : (∑ i with t3 i < t3 0, d3 i 0 ^ (1 : ℝ)) = 0 := hnumFalse0
  have hnorm : (∑ l with l ≠ 0, d3 0 l ^ (1 : ℝ)) = 4 := hnormFalse 0
  unfold invasionWeight
  rw [hμ, hρ, hconn, hnum, hnorm, hpowEps, hpop, Real.rpow_one]
  norm_num

/-- Invasion weight of location one at event one with mobility weights. -/
theorem wFalse11 : invasionWeight t3 pop3 d3 false θ3 1 1 = 4 := by
  have hμ : θ3.mu = 1 := rfl
  have hρ : θ3.rho = 1 := rfl
  have hconn : connectivityExponent false θ3.gamma = 1 := rfl
  have hpop : pop3 1 = 3 := by norm_num [pop3]
  have hnum : (∑ i with t3 i < t3 1, d3 i 1 ^ (1 : ℝ)) = 2 :=
    hnumFalse1 1 (mem_riskSet t3 1)
  have hnorm : (∑ l with l ≠ 1, d3 1 l ^ (1 : ℝ)) = 4 := hnormFalse 1
  unfold invasionWeight
  rw [hμ, hρ, hconn, hnum, hnorm, hpowEps, hpop, Real.rpow_one]
  norm_num

/-- Invasion weight of location two at event one with mobility weights. -/
theorem wFalse12 : invasionWeight t3 pop3 d3 false θ3 1 2 = 5 := by
  have hμ : θ3.mu = 1 := rfl
  have hρ : θ3.rho = 1 := rfl
  have hconn : connectivityExponent false θ3.gamma = 1 := rfl
  have hpop : pop3 2 = 4 := by norm_num [pop3]
  have hmem : (2 : Fin 3) ∈ riskSet t3 1 := by norm_num [riskSet, t3]
  have hnum : (∑ i with t3 i < t3 1, d3 i 2 ^ (1 : ℝ)) = 2 := hnumFalse1 2 hmem
  have hnorm : (∑ l with l ≠ 2, d3 2 l ^ (1 : ℝ)) = 4 := hnormFalse 2
  unfold invasionWeight
  rw [hμ, hρ, hconn, hnum, hnorm, hpowEps, hpop, Real.rpow_one]
  norm_num

/-- Invasion weight of location two at event two with mobility weights. -/
theorem wFalse22 : invasionWeight t3 pop3 d3 false θ3 2 2 = 9 := by
  have hμ : θ3.mu = 1 := rfl
  have hρ : θ3.rho = 1 := rfl
  have hconn : connectivityExponent false θ3.gamma = 1 := rfl
  have hpop : pop3 2 = 4 := by norm_num [pop3]
  have hnum : (∑ i with t3 i < t3 2, d3 i 2 ^ (1 : ℝ)) = 4 := hnumFalse2
  have hnorm : (∑ l with l ≠ 2, d3 2 l ^ (1 : ℝ)) = 4 := hnormFalse 2
  unfold invasionWeight
  rw [hμ, hρ, hconn, hnum, hnorm, hpowEps, hpop, Real.rpow_one]
  norm_num

/-- Total risk-set intensity at event one under baseline A. -/
theorem isumFalseA1 :
    (∑ l ∈ riskSet t3 1, intensity t3 pop3 d3 false θ3 baselineA 1 l) = 18 := by
  have hb : baselineA (t3 1) = 2 := rfl
  simp only [intensity, riskSet]
  rw [hb, Finset.sum_filter, Fin.sum_univ_three,
    ite_eq_right (by simp [t3] : ¬ t3 1 ≤ t3 0),
    ite_eq_left (le_refl _ : t3 1 ≤ t3 1),
    ite_eq_left (by simp [t3] : t3 1 ≤ t3 2),
    wFalse11, wFalse12]
  norm_num

/-- Total risk-set intensity at event one under baseline B. -/
theorem isumFalseB1 :
    (∑ l ∈ riskSet t3 1, intensity t3 pop3 d3 false θ3 baselineB 1 l) = 63 := by
  have hb : baselineB (t3 1) = 7 := rfl
  simp only [intensity, riskSet]
  rw [hb, Finset.sum_filter, Fin.sum_univ_three,
    ite_eq_right (by simp [t3] : ¬ t3 1 ≤ t3 0),
    ite_eq_left (le_refl _ : t3 1 ≤ t3 1),
    ite_eq_left (by simp [t3] : t3 1 ≤ t3 2),
    wFalse11, wFalse12]
  norm_num

/-- Onset probability of location one at event one under baseline A. -/
theorem pFalseA11 : onsetProbability t3 pop3 d3 false θ3 baselineA 1 1 = 4 / 9 := by
  have hb : baselineA (t3 1) = 2 := rfl
  have hint : intensity t3 pop3 d3 false θ3 baselineA 1 1 = 8 := by
    unfold intensity
    rw [hb, wFalse11]
    norm_num
  unfold onsetProbability
  rw [hint, isumFalseA1]
  norm_num

/-- Onset probability of location two at event one under baseline A. -/
theorem pFalseA12 : onsetProbability t3 pop3 d3 false θ3 baselineA 1 2 = 5 / 9 := by
  have hb : baselineA (t3 1) = 2 := rfl
  have hint : intensity t3 pop3 d3 false θ3 baselineA 1 2 = 10 := by
    unfold intensity
    rw [hb, wFalse12]
    norm_num
  unfold onsetProbability
  rw [hint, isumFalseA1]
  norm_num

/-- Onset probability of location one at event one under baseline B. -/
theorem pFalseB11 : onsetProbability t3 pop3 d3 false θ3 baselineB 1 1 = 4 / 9 := by
  have hb : baselineB (t3 1) = 7 := rfl
  have hint : intensity t3 pop3 d3 false θ3 baselineB 1 1 = 28 := by
    unfold intensity
    rw [hb, wFalse11]
    norm_num
  unfold onsetProbability
  rw [hint, isumFalseB1]
  norm_num

/-- Onset probability of location two at event one under baseline B. -/
theorem pFalseB12 : onsetProbability t3 pop3 d3 false θ3 baselineB 1 2 = 5 / 9 := by
  have hb : baselineB (t3 1) = 7 := rfl
  have hint : intensity t3 pop3 d3 false θ3 baselineB 1 2 = 35 := by
    unfold intensity
    rw [hb, wFalse12]
    norm_num
  unfold onsetProbability
  rw [hint, isumFalseB1]
  norm_num

/-- The two baselines give the same onset probability at event one for location one. -/
theorem testBaselineIndep11 :
    onsetProbability t3 pop3 d3 false θ3 baselineB 1 1 =
      onsetProbability t3 pop3 d3 false θ3 baselineA 1 1 := by
  rw [pFalseB11, pFalseA11]

/-- The two baselines give the same onset probability at event one for location two. -/
theorem testBaselineIndep12 :
    onsetProbability t3 pop3 d3 false θ3 baselineB 1 2 =
      onsetProbability t3 pop3 d3 false θ3 baselineA 1 2 := by
  rw [pFalseB12, pFalseA12]

/-- Gravity normalizations are positive on the three-location test with mobility weights. -/
theorem hnormFalsePos : ∀ k,
    0 < (∑ l with l ≠ k, d3 k l ^ connectivityExponent false θ3.gamma) ^ θ3.epsilon := by
  intro k
  have hconn : connectivityExponent false θ3.gamma = 1 := rfl
  rw [hconn, hnormFalse k, hpowEps]
  norm_num

/-- Observed invasion weights are positive on the three-location test with mobility weights. -/
theorem hwposFalse : ∀ j, 0 < invasionWeight t3 pop3 d3 false θ3 j j := by
  intro j
  have hpop : 0 < pop3 j ^ θ3.mu := Real.rpow_pos_of_pos (hpop3 j) _
  have hnum : 0 ≤ ∑ i with t3 i < t3 j, d3 i j ^ connectivityExponent false θ3.gamma := by
    apply Finset.sum_nonneg
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hij : i ≠ j := by
      intro h
      subst h
      exact lt_irrefl _ hi
    have hpos : 0 < d3 i j := by simp [d3, hij]
    exact le_of_lt (Real.rpow_pos_of_pos hpos _)
  have hden : 0 < (∑ l with l ≠ j, d3 j l ^ connectivityExponent false θ3.gamma) ^ θ3.epsilon :=
    hnormFalsePos j
  have hfrac : 0 ≤ pop3 j ^ θ3.mu *
      (∑ i with t3 i < t3 j, d3 i j ^ connectivityExponent false θ3.gamma) /
        (∑ l with l ≠ j, d3 j l ^ connectivityExponent false θ3.gamma) ^ θ3.epsilon :=
    div_nonneg (mul_nonneg (le_of_lt hpop) hnum) (le_of_lt hden)
  have hρ : (0 : ℝ) < θ3.rho := by simp only [θ3]; norm_num
  unfold invasionWeight
  exact add_pos_of_nonneg_of_pos hfrac hρ

/-- Total risk-set intensity is positive at event one under baseline A. -/
theorem hposFalseA1 :
    0 < ∑ l ∈ riskSet t3 1, intensity t3 pop3 d3 false θ3 baselineA 1 l := by
  rw [isumFalseA1]
  norm_num

/-- The non-degenerate parameters lie in the parameter domain with mobility weights. -/
theorem testMemDomain3 : θ3 ∈ parameterDomain t3 pop3 d3 false := by
  unfold parameterDomain
  simp only [Set.mem_ofPred_eq]
  exact ⟨heps3, hrho3, hnormFalsePos, hwposFalse⟩

/-- Baseline cancellation on the three-location test at event one. -/
theorem testCancelFalse1 (k : Fin 3) (hk : k ∈ riskSet t3 1) :
    onsetProbability t3 pop3 d3 false θ3 baselineA 1 k =
      invasionWeight t3 pop3 d3 false θ3 1 k /
        ∑ l ∈ riskSet t3 1, invasionWeight t3 pop3 d3 false θ3 1 l := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 false θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.1 1 k hk

/-- Probability normalization at event one on the three-location test. -/
theorem testNormalizeFalse1 :
    (∀ k ∈ riskSet t3 1,
      onsetProbability t3 pop3 d3 false θ3 baselineA 1 k ∈ Set.Icc 0 1) ∧
    (∑ k ∈ riskSet t3 1,
      onsetProbability t3 pop3 d3 false θ3 baselineA 1 k) = 1 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 false θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.1 1 hnormFalsePos hposFalseA1

/-- Log-likelihood equality on the three-location test. -/
theorem testLogEqFalse :
    logPartialLikelihood t3 pop3 d3 false baselineA θ3 =
      baselineFreeLogLikelihood t3 pop3 d3 false θ3 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 false θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.2.1

/-- Estimate equivalence on the three-location test. -/
theorem testEstimateFalse (estimate : Parameters) :
    IsEstimate t3 pop3 d3 false baselineA estimate ↔
      estimate ∈ parameterDomain t3 pop3 d3 false ∧
        IsMaxOn (baselineFreeLogLikelihood t3 pop3 d3 false)
          (parameterDomain t3 pop3 d3 false) estimate := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 false θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.2.2.1 estimate

/-- Every estimate on the three-location test maximizes the baseline-free likelihood. -/
theorem testEstimateFwd (estimate : Parameters)
    (hest : IsEstimate t3 pop3 d3 false baselineA estimate) :
    estimate ∈ parameterDomain t3 pop3 d3 false ∧
      IsMaxOn (baselineFreeLogLikelihood t3 pop3 d3 false)
        (parameterDomain t3 pop3 d3 false) estimate :=
  (testEstimateFalse estimate).mp hest

/-- Baseline cancellation with distance weights on the three-location test. -/
theorem testCancelTrue3 (k : Fin 3) (hk : k ∈ riskSet t3 1) :
    onsetProbability t3 pop3 d3 true θ3 baselineA 1 k =
      invasionWeight t3 pop3 d3 true θ3 1 k /
        ∑ l ∈ riskSet t3 1, invasionWeight t3 pop3 d3 true θ3 1 l := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 true θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.1 1 k hk

/-- Log-likelihood equality with distance weights on the three-location test. -/
theorem testLogEqTrue3 :
    logPartialLikelihood t3 pop3 d3 true baselineA θ3 =
      baselineFreeLogLikelihood t3 pop3 d3 true θ3 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 true θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.2.1

/-- Estimate equivalence with distance weights on the three-location test. -/
theorem testEstimateTrue3 (estimate : Parameters) :
    IsEstimate t3 pop3 d3 true baselineA estimate ↔
      estimate ∈ parameterDomain t3 pop3 d3 true ∧
        IsMaxOn (baselineFreeLogLikelihood t3 pop3 d3 true)
          (parameterDomain t3 pop3 d3 true) estimate := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 true θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.2.2.1 estimate

private theorem hnormTrue : ∀ k : Fin 3,
    (∑ l with l ≠ k, d3 k l ^ connectivityExponent true θ3.gamma) = 1 := by
  intro k
  fin_cases k <;>
    norm_num [Finset.sum_filter, Fin.sum_univ_three, d3, connectivityExponent, θ3,
      Real.rpow_neg_one]

private theorem hnormTrueValue (k : Fin 3) :
    (∑ l with l ≠ k, d3 k l ^ connectivityExponent true θ3.gamma) ^ θ3.epsilon = 1 := by
  rw [hnormTrue k, Real.one_rpow]

private theorem wTrue11 : invasionWeight t3 pop3 d3 true θ3 1 1 = 5 / 2 := by
  unfold invasionWeight
  rw [hnormTrueValue 1]
  norm_num [θ3, pop3, t3, d3, connectivityExponent, Finset.sum_filter,
    Fin.sum_univ_three, Real.rpow_neg_one]

private theorem wTrue12 : invasionWeight t3 pop3 d3 true θ3 1 2 = 3 := by
  unfold invasionWeight
  rw [hnormTrueValue 2]
  norm_num [θ3, pop3, t3, d3, connectivityExponent, Finset.sum_filter,
    Fin.sum_univ_three, Real.rpow_neg_one]

private theorem isumTrueA1 :
    (∑ l ∈ riskSet t3 1, intensity t3 pop3 d3 true θ3 baselineA 1 l) = 11 := by
  norm_num [riskSet, t3, Finset.sum_filter, Fin.sum_univ_three, intensity,
    baselineA, wTrue11, wTrue12]

private theorem pTrueA11 : onsetProbability t3 pop3 d3 true θ3 baselineA 1 1 = 5 / 11 := by
  unfold onsetProbability
  rw [isumTrueA1]
  norm_num [intensity, baselineA, wTrue11]

private theorem pTrueA12 : onsetProbability t3 pop3 d3 true θ3 baselineA 1 2 = 6 / 11 := by
  unfold onsetProbability
  rw [isumTrueA1]
  norm_num [intensity, baselineA, wTrue12]

private theorem hnormTruePos : ∀ k,
    0 < (∑ l with l ≠ k, d3 k l ^ connectivityExponent true θ3.gamma) ^ θ3.epsilon := by
  intro k
  rw [hnormTrueValue k]
  exact zero_lt_one

private theorem hposTrueA1 :
    0 < ∑ l ∈ riskSet t3 1, intensity t3 pop3 d3 true θ3 baselineA 1 l := by
  rw [isumTrueA1]
  norm_num

private theorem testNormalizeTrue1 :
    (∀ k ∈ riskSet t3 1,
      onsetProbability t3 pop3 d3 true θ3 baselineA 1 k ∈ Set.Icc 0 1) ∧
    (∑ k ∈ riskSet t3 1,
      onsetProbability t3 pop3 d3 true θ3 baselineA 1 k) = 1 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 true θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact h.2.1 1 hnormTruePos hposTrueA1

private noncomputable def baselineVarying : ℝ → ℝ := Real.exp

private theorem hbaseVarying : ∀ s, 0 < baselineVarying s := Real.exp_pos

private theorem testBaselineVarying : baselineVarying (t3 0) ≠ baselineVarying (t3 1) := by
  change Real.exp (t3 0) ≠ Real.exp (t3 1)
  rw [ne_eq, Real.exp_eq_exp]
  norm_num [t3]

private theorem testBaselineVaryingIndep1 (distance : Bool) (k : Fin 3)
    (hk : k ∈ riskSet t3 1) :
    onsetProbability t3 pop3 d3 distance θ3 baselineVarying 1 k =
      onsetProbability t3 pop3 d3 distance θ3 baselineA 1 k := by
  have hv := partialLikelihood_baseline_free 3 t3 pop3 d3 distance θ3 baselineVarying
    ht3 hpop3 hd3 hbaseVarying heps3 hrho3
  have ha := partialLikelihood_baseline_free 3 t3 pop3 d3 distance θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact (hv.1 1 k hk).trans (ha.1 1 k hk).symm

private theorem testBaselineVaryingIndep11 :
    onsetProbability t3 pop3 d3 false θ3 baselineVarying 1 1 = 4 / 9 := by
  rw [testBaselineVaryingIndep1 false 1 (mem_riskSet t3 1), pFalseA11]

private theorem testBaselineVaryingIndep12 :
    onsetProbability t3 pop3 d3 false θ3 baselineVarying 1 2 = 5 / 9 := by
  have hk : (2 : Fin 3) ∈ riskSet t3 1 := by norm_num [riskSet, t3]
  rw [testBaselineVaryingIndep1 false 2 hk, pFalseA12]

private theorem testLogEqVarying (distance : Bool) :
    logPartialLikelihood t3 pop3 d3 distance baselineVarying θ3 =
      baselineFreeLogLikelihood t3 pop3 d3 distance θ3 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 distance θ3 baselineVarying
    ht3 hpop3 hd3 hbaseVarying heps3 hrho3
  exact h.2.2.1

private theorem testLogBaselineVaryingIndep (distance : Bool) :
    logPartialLikelihood t3 pop3 d3 distance baselineVarying θ3 =
      logPartialLikelihood t3 pop3 d3 distance baselineA θ3 := by
  have h := partialLikelihood_baseline_free 3 t3 pop3 d3 distance θ3 baselineA
    ht3 hpop3 hd3 hbaseA heps3 hrho3
  exact (testLogEqVarying distance).trans h.2.2.1.symm

end DomainsTest.Biology.GravityInvasion
