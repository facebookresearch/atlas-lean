/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-!
# Site clustering by pairwise agreement

For a single site, the mean of the normalized agreement scores conditional on the rate
is the exponential distance profile under a pairwise equal-input assumption. The profile
satisfies a quantitative separation bound on nonempty sets of pairs of bounded lengths.
These are the mean and separation parts of the ATLAS page *Site clustering statistic for
rate variation*. Neither result requires independence of the pairs.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Cslib.Bioinformatics.Phylogenetics.SiteClustering

variable {X S : Type*}

/-- Sparsity of a set of leaf pairs relative to supplied path edge sets and distances.
For a finite leaf type $X$, distinct selected pairs have disjoint paths, there are at
least $γ |X|$ selected pairs, and each selected distance lies in $[2f,M]$. Each pair
is recorded in one chosen orientation. -/
def IsSparse {E : Type*} [Fintype X] (pairs : Finset (X × X)) (path : X → X → Set E)
    (d : X → X → ℝ) (γ f M : ℝ) : Prop :=
  (pairs : Set (X × X)).Pairwise (fun p q => Disjoint (path p.1 p.2) (path q.1 q.2)) ∧
    γ * Fintype.card X ≤ pairs.card ∧ ∀ p ∈ pairs, d p.1 p.2 ∈ Set.Icc (2 * f) M

/-- The exponential distance profile at a real rate $t$: the average of $e^{-t d(a,b)}$
over the selected leaf pairs $(a,b)$, with empty average zero. -/
def profile (pairs : Finset (X × X)) (d : X → X → ℝ) (t : ℝ) : ℝ :=
  𝔼 p ∈ pairs, Real.exp (-t * d p.1 p.2)

/-- For a nonempty set of leaf pairs with distances in $[2f,M]$, where $f ≥ 0$, the
profile at rate $s$ exceeds that at $t ≥ 0$ by at least $e^{-tM}(e^{2fβ}-1)$ whenever
$t-s ≥ β ≥ 0$. The bound also holds for negative $s$. -/
theorem profile_separation {pairs : Finset (X × X)} {d : X → X → ℝ} {f M s t β : ℝ}
    (hne : pairs.Nonempty) (hd : ∀ p ∈ pairs, d p.1 p.2 ∈ Set.Icc (2 * f) M)
    (hf : 0 ≤ f) (ht : 0 ≤ t) (hβ : 0 ≤ β) (hgap : β ≤ t - s) :
    Real.exp (-t * M) * (Real.exp (2 * f * β) - 1) ≤ profile pairs d s - profile pairs d t := by
  unfold profile
  rw [← Finset.expect_sub_distrib]
  apply Finset.le_expect hne
  intro p hp
  obtain ⟨hl, hu⟩ := hd p hp
  have hmul := mul_le_mul hl hgap hβ ((by positivity : 0 ≤ 2 * f).trans hl)
  calc
    _ ≤ Real.exp (-t * d p.1 p.2) * (Real.exp (d p.1 p.2 * (t - s)) - 1) := by
      apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr ht)))
        (sub_le_sub (Real.exp_le_exp.mpr hmul) le_rfl) _ (Real.exp_pos _).le
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
    _ = _ := by rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring

variable [Fintype S] [DecidableEq S]

/-- The average normalized agreement for one site with leaf states $σ$. For state
weights $π$ and $q=\sum_x π_x^2$, each pair contributes its equality indicator minus
$q$, divided by $1-q$. The score is zero for an empty pair set or $q=1$. -/
def statistic (pairs : Finset (X × X)) (π : S → ℝ) (σ : X → S) : ℝ :=
  let q := ∑ x, π x ^ 2
  𝔼 p ∈ pairs, ((if σ p.1 = σ p.2 then 1 else 0) - q) / (1 - q)

private theorem diagonal_sum {π : S → ℝ} (hπ : ∑ x, π x = 1) (c : ℝ) :
    ∑ x, π x * stickyKernel π c x x = (∑ x, π x ^ 2) + (1 - ∑ x, π x ^ 2) * c := by
  calc
    _ = ∑ x, (π x * c + (1 - c) * π x ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [stickyKernel_apply, ite_eq_left rfl]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ]; ring

/-- On a probability space, let $Λ$ be a measurable real site rate and $σ$ the random
leaf states. Assume each selected pair has a measurable agreement event and its conditional
agreement probability given $Λ$ is the diagonal mass of the joint weights
$π_x K_{xy}$, where $K$ keeps a state with weight $e^{-Λd(a,b)}$ and otherwise redraws
from $π$. For real weights summing to one with $\sum_x π_x^2 ≠ 1$, the conditional mean
of the normalized statistic equals the profile at $Λ$ almost surely, including for an
empty pair set. The probability interpretation of the weights requires nonnegative $π$
and nonnegative scaled distances. -/
theorem condExp_statistic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {pairs : Finset (X × X)} {π : S → ℝ} {σ : Ω → X → S} {d : X → X → ℝ} {Λ : Ω → ℝ}
    (hπ : ∑ x, π x = 1) (hq : 1 - ∑ x, π x ^ 2 ≠ 0) (hΛ : Measurable Λ)
    (hmeas : ∀ p ∈ pairs, MeasurableSet {ω | σ ω p.1 = σ ω p.2})
    (hpair : ∀ p ∈ pairs, μ[fun ω => if σ ω p.1 = σ ω p.2 then (1 : ℝ) else 0 |
        MeasurableSpace.comap Λ inferInstance] =ᵐ[μ]
      fun ω => ∑ x, π x * stickyKernel π (Real.exp (-Λ ω * d p.1 p.2)) x x) :
    μ[fun ω => statistic pairs π (σ ω) | MeasurableSpace.comap Λ inferInstance] =ᵐ[μ]
      fun ω => profile pairs d (Λ ω) := by
  let m := MeasurableSpace.comap Λ inferInstance
  let q := ∑ x, π x ^ 2
  let I (p : X × X) (ω : Ω) : ℝ := if σ ω p.1 = σ ω p.2 then 1 else 0
  let Y (p : X × X) := I p - fun _ => q
  have hI (p) (hp : p ∈ pairs) : Integrable (I p) μ := by
    refine ((integrable_const (μ := μ) (1 : ℝ)).indicator (hmeas p hp)).congr ?_
    exact Filter.Eventually.of_forall fun ω => by simp [Set.indicator, I]
  have hY (p) (hp : p ∈ pairs) : Integrable (Y p) μ := (hI p hp).sub (integrable_const q)
  have hmean (p) (hp : p ∈ pairs) : μ[Y p | m] =ᵐ[μ]
      fun ω => (1 - q) * Real.exp (-Λ ω * d p.1 p.2) := by
    refine (condExp_sub (hI p hp) (integrable_const q) m).trans ?_
    rw [condExp_const (measurable_iff_comap_le.mp hΛ)]
    filter_upwards [hpair p hp] with ω hw
    change μ[I p | m] ω = _ at hw
    rw [Pi.sub_apply, hw, diagonal_sum hπ, add_sub_cancel_left]
  let a := (pairs.card : ℝ)⁻¹ * (1 - q)⁻¹
  have hstat : (fun ω => statistic pairs π (σ ω)) = a • ∑ p ∈ pairs, Y p := by
    ext ω
    simp only [statistic, Finset.expect_eq_sum_div_card, ← Finset.mul_sum, Pi.smul_apply,
      Finset.sum_apply, Pi.sub_apply, smul_eq_mul, a, Y, I, q, div_eq_inv_mul, mul_assoc]
  rw [hstat]
  refine (condExp_smul a _ m).trans ?_
  filter_upwards [condExp_finsetSum hY m, (Filter.eventually_all_finset pairs).mpr hmean]
    with ω hsum hω
  rw [Pi.smul_apply, hsum, Finset.sum_apply, Finset.sum_congr rfl hω, ← Finset.mul_sum,
    smul_eq_mul, profile, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  dsimp only [a]
  rw [mul_assoc, inv_mul_cancel_left₀ hq]

end Cslib.Bioinformatics.Phylogenetics.SiteClustering
