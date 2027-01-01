/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AdaptiveShrinkage

/-!
# Local false discovery and sign rates

`WantedExt.Biology.LocalFalseDiscoveryRateWanted.lfdr`,
`WantedExt.Biology.LocalFalseDiscoveryRateWanted.lfsr`,
`WantedExt.Biology.LocalFalseDiscoveryRateWanted.signErrorProb`, and
`WantedExt.Biology.LocalFalseDiscoveryRateWanted.meanLFSR` define posterior null probabilities,
local sign rates, declared-sign error probabilities, and their finite-selection mean.

## Main results

`WantedExt.Biology.LocalFalseDiscoveryRateWanted.local_false_discovery_sign_rates` proves the
local bounds and mean optimality for arbitrary nonnegative `σ, s` and real `πHat` whenever each
posterior is a probability measure (with `Γ.Nonempty` for the mean). The proof uses
inclusion–exclusion for the closed half-lines and chooses the smaller sign-error probability for
each effect.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The upper bound
and mean optimality are not stated there.
-/

@[expose] public section

namespace WantedExt.Biology.LocalFalseDiscoveryRateWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The **local false discovery rate** for one effect: the posterior probability that the effect
is exactly zero, given the observed estimate `x` with standard error `s` at weights `π`. -/
noncomputable def lfdr (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  (AdaptiveShrinkageWanted.posterior K σ π s x {0}).toReal

/-- The **local false sign rate** for one effect: the smaller of the posterior probabilities of
the effect being nonnegative and nonpositive, i.e. the posterior probability of getting the sign
wrong if forced to declare it positive or negative. -/
noncomputable def lfsr (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  min ((AdaptiveShrinkageWanted.posterior K σ π s x {b | 0 ≤ b}).toReal)
    ((AdaptiveShrinkageWanted.posterior K σ π s x {b | b ≤ 0}).toReal)

/-- The posterior probability of a sign error for one effect under a declared sign: declaring
positive errs on `{b | b ≤ 0}` and declaring negative errs on `{b | 0 ≤ b}`; both include the
null `b = 0`, where any sign declaration is wrong. -/
noncomputable def signErrorProb (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) (declarePositive : Bool) : ℝ :=
  if declarePositive = true then
    (AdaptiveShrinkageWanted.posterior K σ π s x {b | b ≤ 0}).toReal
  else
    (AdaptiveShrinkageWanted.posterior K σ π s x {b | 0 ≤ b}).toReal

/-- The mean local false sign rate over a set `Γ` of effects with declared signs. -/
noncomputable def meanLFSR (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0) (x : Fin J → ℝ) (π : Fin (K + 1) → ℝ)
    (Γ : Finset (Fin J)) : ℝ :=
  (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, lfsr K σ π (s j) (x j)

private theorem probability_sign_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.real {0} ≤ min (μ.real {b | 0 ≤ b}) (μ.real {b | b ≤ 0}) ∧
      min (μ.real {b | 0 ≤ b}) (μ.real {b | b ≤ 0}) ≤ 1 / 2 + 1 / 2 * μ.real {0} := by
  have hleft : ({0} : Set ℝ) ⊆ {b | 0 ≤ b} := by
    intro b hb
    simpa only [Set.mem_singleton_iff.mp hb, Set.mem_ofPred_eq] using (le_rfl : (0 : ℝ) ≤ 0)
  have hright : ({0} : Set ℝ) ⊆ {b | b ≤ 0} := by
    intro b hb
    simpa only [Set.mem_singleton_iff.mp hb, Set.mem_ofPred_eq] using (le_rfl : (0 : ℝ) ≤ 0)
  have hcover : ({b : ℝ | 0 ≤ b} ∪ {b | b ≤ 0}) = Set.univ := by
    ext b
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total 0 b
  have hinter : ({b : ℝ | 0 ≤ b} ∩ {b | b ≤ 0}) = {0} := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  have hsum := measureReal_union_add_inter (μ := μ) (s := {b : ℝ | 0 ≤ b})
    (t := {b : ℝ | b ≤ 0}) measurableSet_Iic
  rw [hcover, hinter, probReal_univ] at hsum
  constructor
  · exact le_min (measureReal_mono hleft) (measureReal_mono hright)
  · linarith [min_le_left (μ.real {b | 0 ≤ b}) (μ.real {b | b ≤ 0}),
      min_le_right (μ.real {b | 0 ≤ b}) (μ.real {b | b ≤ 0})]

/-- **Bounds on the local false sign rate and optimality of its mean.**
For arbitrary nonnegative scales `σ` and standard errors `s`, arbitrary real weights `πHat`, and
observations `x` such that each posterior is a probability measure (`hprob`), each effect's local
false discovery rate `lfdr` (posterior probability of a null effect) and local false sign rate
`lfsr` (minimum posterior error over the two sign declarations) satisfy
`lfdr ≤ lfsr ≤ 1/2 + 1/2 * lfdr`. For a nonempty set `Γ` of effects with declared signs, the mean
`lfsr` over `Γ` is the least posterior mean sign-error rate over `Γ` that a choice of sign
declarations achieves, and some choice attains it.

In particular, this applies to the adaptive shrinkage model with fitted simplex weights `πHat`,
though neither the simplex constraint nor strict positivity of `σ, s` is a premise: only `hprob`
is needed (with `Γ.Nonempty` so the mean is well defined).

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). The source defines
`lfdr` and `lfsr` (Equations (2.6) and (2.7)), notes `lfdr ≤ lfsr`, and gives an average over `Γ`
(Equation (2.8)) as an estimate of the proportion of sign errors; the upper bound
`lfsr ≤ 1/2 + 1/2 * lfdr` and the optimality of the mean `lfsr` over sign declarations are not
stated there. -/
public theorem local_false_discovery_sign_rates
    (J K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0)
    (s : Fin J → ℝ≥0)
    (πHat : Fin (K + 1) → ℝ)
    (x : Fin J → ℝ)
    (hprob : ∀ j, IsProbabilityMeasure
      (AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j))) :
    (∀ j, lfdr K σ πHat (s j) (x j) ≤ lfsr K σ πHat (s j) (x j) ∧
      lfsr K σ πHat (s j) (x j)
        ≤ 1 / 2 + 1 / 2 * lfdr K σ πHat (s j) (x j)) ∧
    ∀ Γ : Finset (Fin J), Γ.Nonempty →
      (∀ δ : Fin J → Bool, meanLFSR J K σ s x πHat Γ ≤
        (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, signErrorProb K σ πHat (s j) (x j) (δ j)) ∧
      ∃ δ : Fin J → Bool, meanLFSR J K σ s x πHat Γ =
        (Γ.card : ℝ)⁻¹ * ∑ j ∈ Γ, signErrorProb K σ πHat (s j) (x j) (δ j)
    := by
  classical
  have herror (j : Fin J) (δ : Bool) :
      lfsr K σ πHat (s j) (x j) ≤ signErrorProb K σ πHat (s j) (x j) δ := by
    cases δ <;> simp [signErrorProb, lfsr]
  constructor
  · intro j
    let _ := hprob j
    exact probability_sign_bounds (AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j))
  · intro Γ _
    constructor
    · intro δ
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => herror j (δ j))
        (inv_nonneg.mpr (Nat.cast_nonneg Γ.card))
    · refine ⟨fun j => if
        (AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j) {b | 0 ≤ b}).toReal ≤
        (AdaptiveShrinkageWanted.posterior K σ πHat (s j) (x j) {b | b ≤ 0}).toReal
        then false else true, ?_⟩
      unfold meanLFSR
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp
      split_ifs with h
      · simp [signErrorProb, lfsr, min_eq_left h]
      · simp [signErrorProb, lfsr, min_eq_right (le_of_not_ge h)]

end WantedExt.Biology.LocalFalseDiscoveryRateWanted
