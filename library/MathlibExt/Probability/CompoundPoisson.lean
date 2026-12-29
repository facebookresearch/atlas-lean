/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.Probability.CompoundSum
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Moments of a compound Poisson sum

A *compound Poisson sum* adds a random number `N` of independent counts, each with the Poisson
law `Po(m)`, the count `N` being independent of the whole sequence of summands. Since a Poisson
count with mean `m` has variance `m`, the general mean and variance of a compound sum
(`MathlibExt.Probability.compoundSum_moments`) become

`E[S] = m E[N]` and `Var[S] = m E[N] + m² Var[N]`.

So `Var[S] - E[S] = m² Var[N] ≥ 0`: a compound Poisson sum is never underdispersed, and it is
strictly overdispersed relative to a Poisson count with the same mean as soon as `m > 0` and the
number of summands is not almost surely constant.

## Main results

* `compoundPoisson_moments`: the sum is square integrable, with the mean and variance above.
* `compoundPoisson_overdispersion`: `E[S] ≤ Var[S]`, strictly when `m > 0` and `Var[N] > 0`.

## References

* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Eqs. (4)–(6) and (14)–(16), where `N` counts the branches or nodes of a
  cell tree and the summands are the numbers of mutations they carry.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The real cast of a `Po(m)` count is square integrable. -/
private lemma memLp_natCast_poissonMeasure (m : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure m) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure m)

/-- **Moments of a compound Poisson sum.** Let `N` be a natural-valued random variable whose
real cast is square integrable, and let `X 0, X 1, …` be mutually independent natural-valued
random variables, each with the Poisson law `Po(m)` of mean `m ≥ 0`, such that `N` is
independent of the whole sequence `(X i)`. Then the sum `S = X 0 + ⋯ + X (N - 1)` of the first
`N` of them (`S = 0` when `N = 0`), cast to `ℝ`, is square integrable, with mean
`E[S] = m E[N]` and variance `Var[S] = m E[N] + m² Var[N]`. The count `N` need not be bounded.
`N` is not assumed to be measurable, and `P` is not assumed to be a probability measure. -/
theorem compoundPoisson_moments {N : Ω → ℕ} {X : ℕ → Ω → ℕ} {m : ℝ≥0}
    (hN₂ : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hX : ∀ i, HasLaw (X i) (poissonMeasure m) P) (hiid : iIndepFun X P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    let S := fun ω ↦ ((∑ i ∈ Finset.range (N ω), X i ω : ℕ) : ℝ)
    MemLp S 2 P ∧ P[S] = (m : ℝ) * P[fun ω ↦ (N ω : ℝ)] ∧
      Var[S; P] = (m : ℝ) * P[fun ω ↦ (N ω : ℝ)] + (m : ℝ) ^ 2 * Var[fun ω ↦ (N ω : ℝ); P] := by
  intro S
  have : IsProbabilityMeasure P := by
    constructor
    rw [← Set.preimage_univ (f := X 0), ← Measure.map_apply_of_aemeasurable (hX 0).aemeasurable
      MeasurableSet.univ, (hX 0).map_eq, measure_univ]
  have hN : AEMeasurable N P := by
    exact ((Nat.measurable_floor (R := ℝ)).comp_aemeasurable
      hN₂.aestronglyMeasurable.aemeasurable).congr
        (Filter.Eventually.of_forall fun ω => Nat.floor_natCast (N ω))
  -- The real-valued summands.
  let Y (i : ℕ) (ω : Ω) : ℝ := X i ω
  have hcast : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_from_nat
  have hY₂ : MemLp (Y 0) 2 P := (hX 0).memLp_comp (memLp_natCast_poissonMeasure m)
  have hYiid : iIndepFun Y P := hiid.comp (fun _ n ↦ (n : ℝ)) fun _ ↦ hcast
  have hYid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((hX i).identDistrib (hX 0)).comp hcast
  have hNY : IndepFun N (fun ω i ↦ Y i ω) P :=
    hNX.comp measurable_id (measurable_pi_iff.2 fun i ↦ hcast.comp (measurable_pi_apply i))
  obtain ⟨hmem, hmean, hvar⟩ := compoundSum_moments hN hN₂ hY₂ hYiid hYid hNY
  have hS : S = fun ω ↦ ∑ i ∈ Finset.range (N ω), Y i ω := by
    funext ω
    simp [S, Y]
  have hE : P[Y 0] = (m : ℝ) := by
    change P[(fun n : ℕ ↦ (n : ℝ)) ∘ X 0] = _
    rw [(hX 0).integral_comp hcast.aestronglyMeasurable, integral_natCast_poissonMeasure]
  have hV : Var[Y 0; P] = (m : ℝ) := by
    change Var[(fun n : ℕ ↦ (n : ℝ)) ∘ X 0; P] = _
    rw [← variance_map hcast.aemeasurable (hX 0).aemeasurable, (hX 0).map_eq,
      variance_natCast_poissonMeasure]
  rw [hS]
  refine ⟨hmem, ?_, ?_⟩
  · rw [hmean, hE, mul_comm]
  · rw [hvar, hE, hV]
    ring

/-- **A compound Poisson sum is overdispersed.** Under the hypotheses of
`compoundPoisson_moments`, the sum `S = X 0 + ⋯ + X (N - 1)` satisfies `E[S] ≤ Var[S]`, and
`E[S] < Var[S]` when moreover `m > 0` and `Var[N] > 0`. `N` is not assumed to be measurable, and `P`
is not assumed to be a probability measure. -/
theorem compoundPoisson_overdispersion {N : Ω → ℕ} {X : ℕ → Ω → ℕ} {m : ℝ≥0}
    (hN₂ : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hX : ∀ i, HasLaw (X i) (poissonMeasure m) P) (hiid : iIndepFun X P)
    (hNX : IndepFun N (fun ω i ↦ X i ω) P) :
    let S := fun ω ↦ ((∑ i ∈ Finset.range (N ω), X i ω : ℕ) : ℝ)
    P[S] ≤ Var[S; P] ∧ (0 < m → 0 < Var[fun ω ↦ (N ω : ℝ); P] → P[S] < Var[S; P]) := by
  intro S
  obtain ⟨-, hmean, hvar⟩ := compoundPoisson_moments hN₂ hX hiid hNX
  have hv : 0 ≤ Var[fun ω ↦ (N ω : ℝ); P] := variance_nonneg _ _
  refine ⟨?_, fun hm hpos ↦ ?_⟩
  · rw [hmean, hvar]
    nlinarith [sq_nonneg (m : ℝ)]
  · rw [hmean, hvar]
    have : (0 : ℝ) < m := hm
    nlinarith [mul_pos (pow_pos this 2) hpos]

end MathlibExt.Probability
