/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-! Tests for the maximum credible population allele frequency: the source's recessive example
for primary ciliary dyskinesia; a heterozygous parental generation in which the dominant bound
`q ≤ q_max` fails under exact Hardy–Weinberg proportions while the carrier-frequency bound holds
with equality; the maximum tolerated counts of the source's worked example of the filtering allele
frequency (`n = 100000`, `k = 3`, the frequencies `1/100000` and `1/200000`) and the filtering
allele frequency of that variant, about `8.17 · 10⁻⁶` as the source says; the closed form
`log (20/19) / n` for a singleton; and the junk values at `k = 0` and `n = 0`. -/

namespace DomainsTest.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency

open Finset ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open WantedExt.Biology.StatisticalGenetics.BernsteinABOWanted (carrierProb)
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted (prevalence)
open Domains.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency

/-! ### The recessive formula -/

/-- Primary ciliary dyskinesia (Whiffin et al. 2017, Results): prevalence `1/10000`, maximum
genetic contribution `0.09`, maximum allelic contribution `0.57` and penetrance `1/2` give the
source's product `√(1/10000) · 0.57 · √0.09 · (1/√0.5)`. -/
example : maxCredibleAFRecessive (1 / 10000) (9 / 100) (57 / 100) (1 / 2) =
    Real.sqrt (1 / 10000) * (57 / 100) * Real.sqrt (9 / 100) * (1 / Real.sqrt (1 / 2)) :=
  maxCredibleAFRecessive_eq (by norm_num) (by norm_num) _ _

/-- Its value is `171 · √2 / 100000`, between `2.418 · 10⁻³` and `2.419 · 10⁻³` (the source's
`2.42 × 10⁻³`). -/
example : 2418 / 1000000 < maxCredibleAFRecessive (1 / 10000) (9 / 100) (57 / 100) (1 / 2) ∧
    maxCredibleAFRecessive (1 / 10000) (9 / 100) (57 / 100) (1 / 2) < 2419 / 1000000 := by
  have h : maxCredibleAFRecessive (1 / 10000) (9 / 100) (57 / 100) (1 / 2) =
      171 / 100000 * Real.sqrt 2 := by
    rw [maxCredibleAFRecessive,
      show (1 / 10000 : ℝ) * (9 / 100) / (1 / 2) = (3 / 1000) ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h1 : (141421 / 100000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 2 < 141422 / 100000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [h]
  constructor <;> linarith

/-! ### A heterozygous parental generation -/

/-- Every parent is the heterozygote `(true, false)`. -/
noncomputable abbrev het : PMF (Bool × Bool) := PMF.pure (true, false)

/-- Being affected exactly when carrying the allele `true`. -/
abbrev carrierPenetrance (g : Bool × Bool) : ℝ := if g.1 = true ∨ g.2 = true then 1 else 0

theorem gamete_het (a : Bool) : gamete het a = 2⁻¹ := by
  cases a <;> simp [gamete_apply, PMF.pure_apply]

theorem offspring_het (g : Bool × Bool) : (offspring het g).toReal = 1 / 4 := by
  rw [show g = (g.1, g.2) from rfl, offspring_apply, gamete_het, gamete_het]
  norm_num [ENNReal.toReal_inv]

/-- The allele `true` has frequency `1/2`, and its carriers frequency `1 - (1 - 1/2)² = 3/4`. -/
example : (gamete het true).toReal = 1 / 2 := by
  rw [gamete_het]
  norm_num [ENNReal.toReal_inv]

example : ∑ g ∈ univ.filter (fun g : Bool × Bool => g.1 = true ∨ g.2 = true),
    (offspring het g).toReal = 3 / 4 := by
  rw [sum_offspring_toReal_carriers, gamete_het]
  norm_num [carrierProb, ENNReal.toReal_inv]

/-- With every carrier affected and nobody else, the prevalence is `π = 3/4`, all cases are
attributable to `true` (`A = 1`) and the penetrance is `φ = 1`. The hypotheses of the dominant
model hold, but the allele frequency `1/2` exceeds `q_max = π · A / (2 · φ) = 3/8`: the bound
`q ≤ q_max` holds only to first order in `q`. The carrier-frequency bound
`carrierProb q ≤ 2 · q_max` holds, with equality. -/
example :
    prevalence (fun g => (offspring het g).toReal) carrierPenetrance ≤ 3 / 4 ∧
    ∑ g ∈ univ.filter (fun g : Bool × Bool => g.1 = true ∨ g.2 = true),
        (offspring het g).toReal * carrierPenetrance g ≤
      1 * prevalence (fun g => (offspring het g).toReal) carrierPenetrance ∧
    1 * ∑ g ∈ univ.filter (fun g : Bool × Bool => g.1 = true ∨ g.2 = true),
        (offspring het g).toReal ≤
      ∑ g ∈ univ.filter (fun g : Bool × Bool => g.1 = true ∨ g.2 = true),
        (offspring het g).toReal * carrierPenetrance g ∧
    maxCredibleAFDominant (3 / 4) 1 1 < (gamete het true).toReal ∧
    carrierProb (gamete het true).toReal = 2 * maxCredibleAFDominant (3 / 4) 1 1 := by
  simp only [prevalence, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    offspring_het, gamete_het, maxCredibleAFDominant, carrierPenetrance, carrierProb]
  norm_num [ENNReal.toReal_inv]

/-- Being affected exactly when homozygous for `true`. -/
abbrev homPenetrance (g : Bool × Bool) : ℝ := if g = (true, true) then 1 else 0

/-- The recessive bound is attained: with `S = {true}` and the homozygotes `(true, true)`
affected, the prevalence is `π = 1/4`, all cases are due to the gene (`G = 1`), the penetrance
is `φ = 1` and `true` is all of the gene's pathogenic alleles (`A = 1`); the allele frequency
`1/2` equals `A · √(π · G / φ)`. -/
example :
    prevalence (fun g => (offspring het g).toReal) homPenetrance ≤ 1 / 4 ∧
    ∑ g ∈ ({true} : Finset Bool) ×ˢ {true}, (offspring het g).toReal * homPenetrance g ≤
      1 * prevalence (fun g => (offspring het g).toReal) homPenetrance ∧
    1 * ∑ g ∈ ({true} : Finset Bool) ×ˢ {true}, (offspring het g).toReal ≤
      ∑ g ∈ ({true} : Finset Bool) ×ˢ {true}, (offspring het g).toReal * homPenetrance g ∧
    (gamete het true).toReal ≤ 1 * ∑ a ∈ ({true} : Finset Bool), (gamete het a).toReal ∧
    (gamete het true).toReal = maxCredibleAFRecessive (1 / 4) 1 1 1 := by
  have hs : Real.sqrt (1 / 4 * 1 / 1) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) * 1 / 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [prevalence, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.singleton_product_singleton, Finset.sum_singleton, offspring_het, gamete_het,
    maxCredibleAFRecessive, homPenetrance, hs]
  norm_num [ENNReal.toReal_inv]

/-! ### Maximum tolerated counts -/

/-- With no chromosomes, or at frequency `0`, the Poisson mean is `0` and nothing is tolerated. -/
example (q : ℝ) : maxToleratedCount 0 q = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by norm_num [poissonCDF_zero_left]))

example (n : ℕ) : maxToleratedCount n 0 = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (by norm_num [poissonCDF_zero_left]))

/-- The source's worked example (Supplementary Methods): at frequency `1/100000` in `100000`
chromosomes, the Poisson mean is `1` and the maximum tolerated count is `3`. -/
theorem maxToleratedCount_mean_one : maxToleratedCount 100000 (1 / 100000) = 3 := by
  have hx : ((100000 : ℕ) : ℝ) * (1 / 100000) = 1 := by norm_num
  refine maxToleratedCount_eq_succ (by norm_num) (c := 2) ?_ ?_
  · rw [hx]
    refine le_poissonCDF_of_exp_le (by simpa using Real.exp_one_lt_d9.le) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  · rw [hx]
    refine poissonCDF_lt_of_le_exp (by simpa using Real.exp_one_gt_d9.le) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]

/-- At frequency `1/200000` the Poisson mean is `1/2` and the maximum tolerated count is `2`. -/
theorem maxToleratedCount_mean_half : maxToleratedCount 100000 (1 / 200000) = 2 := by
  have hx : ((100000 : ℕ) : ℝ) * (1 / 200000) = 1 / 2 := by norm_num
  have hU : Real.exp (1 / 2) ≤ (16488 / 10000) ^ 1 :=
    exp_le_of_exp_div_le (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial])
  have hL : ∑ i ∈ range 3, (1 / 2 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (1 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  refine maxToleratedCount_eq_succ (by norm_num) (c := 1) ?_ ?_
  · rw [hx]
    refine le_poissonCDF_of_exp_le hU ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  · rw [hx]
    refine poissonCDF_lt_of_le_exp hL ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]

/-! ### Filtering allele frequencies -/

/-- A variant seen `3` times in `100000` chromosomes is flagged for a disorder whose maximum
credible frequency is `1/200000`, whose tolerated count `2` it exceeds, but not for one whose
maximum credible frequency is `1/100000`, whose tolerated count is `3` (the source's example). -/
example : (1 / 200000 : ℝ) ≤ filteringAF 100000 3 ∧ ¬(1 / 100000 : ℝ) ≤ filteringAF 100000 3 := by
  rw [le_filteringAF_iff (by norm_num) 3 (by norm_num),
    le_filteringAF_iff (by norm_num) 3 (by norm_num), maxToleratedCount_mean_half,
    maxToleratedCount_mean_one]
  decide

/-- That variant's filtering allele frequency is between `8.17 · 10⁻⁶` and `8.18 · 10⁻⁶` (the
source's "approximately 8.17e-6"). -/
example : 817 / 100000000 ≤ filteringAF 100000 3 ∧ filteringAF 100000 3 < 818 / 100000000 := by
  have hU : Real.exp (817 / 1000) ≤ (22637 / 10000) ^ 1 :=
    exp_le_of_exp_div_le (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial])
  have hL : ∑ i ∈ range 12, (818 / 1000 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (818 / 1000) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 12
  have hlo : (817 / 1000 : ℝ) ≤ garwoodUpper (19 / 20) 2 := by
    refine (le_garwoodUpper_iff (by norm_num) (by norm_num) 2 (by norm_num)).2 ?_
    refine le_poissonCDF_of_exp_le hU ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hhi : garwoodUpper (19 / 20) 2 < 818 / 1000 := by
    refine lt_of_not_ge fun h => ?_
    have h' := (le_garwoodUpper_iff (by norm_num) (by norm_num) 2 (by norm_num)).1 h
    refine h'.not_gt (poissonCDF_lt_of_le_exp hL ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  rw [show (3 : ℕ) = 2 + 1 from rfl, filteringAF_succ (by norm_num) 2]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    push_cast
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- A singleton among `n > 0` chromosomes has filtering allele frequency `log (20/19) / n`. -/
example {n : ℕ} (hn : 0 < n) : filteringAF n 1 = Real.log (20 / 19) / n := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, filteringAF_succ hn,
    garwoodUpper_zero (by norm_num) (by norm_num)]
  norm_num

/-- Junk values: no frequency is rejected by a count of `0`, and with no chromosomes every
frequency is rejected by a positive count, an unbounded set whose `sSup` is `0`. -/
example (n : ℕ) : filteringAF n 0 = 0 := filteringAF_zero_right n

example : filteringAF 0 1 = 0 := by
  have h : {f : ℝ | 0 ≤ f ∧ maxToleratedCount 0 f < 1} = Set.Ici 0 := by
    ext f
    have : maxToleratedCount 0 f = 0 :=
      Nat.sInf_eq_zero.2 (Or.inl (by norm_num [poissonCDF_zero_left]))
    simp [this]
  rw [filteringAF, h]
  exact Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)

end DomainsTest.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency
