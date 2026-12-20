/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Adaptive Monte Carlo recovery of full-MC Benjamini–Hochberg discoveries

Finite sample pools, the adaptive procedure, and its wanted correctness and FDR guarantee.
-/

@[expose] public section

namespace WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting

abbrev SamplePool (m n : ℕ) := Fin m → Fin n → Bool

abbrev RevealOrder (m n : ℕ) := Fin m → Equiv.Perm (Fin n)

instance (m n : ℕ) : MeasurableSpace (RevealOrder m n) := ⊤

/-- Independent uniform permutations reveal each hypothesis's finite pool without replacement. -/
noncomputable def revealLaw (m n : ℕ) : Measure (RevealOrder m n) := uniformOn Set.univ

/-- The add-one full-Monte-Carlo p-value of hypothesis `i`: one plus the number of `j` with
`B i j = true`, divided by `n + 1`. -/
noncomputable def fullMonteCarloPValue {m n : ℕ} (B : SamplePool m n) (i : Fin m) : ℝ :=
  (1 + ∑ j : Fin n, if B i j then (1 : ℝ) else 0) / (n + 1 : ℕ)

/-- Cumulative samples after batches `1, …, l`: `min(n, ⌈γ⌉ + … + ⌈γ^l⌉)`. -/
noncomputable def sampleCount (γ : ℝ) (n l : ℕ) : ℕ :=
  min n (∑ j ∈ Finset.range l, Nat.ceil (γ ^ (j + 1)))

/-- The number of positive indicators among the first `s` entries of hypothesis `i`'s pool in
the reveal order `σ i`: the number of `j : Fin n` with `j < s` and `B i (σ i j) = true`. -/
def observedCount {m n : ℕ} (B : SamplePool m n) (σ : RevealOrder m n)
    (i : Fin m) (s : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < s ∧ B i (σ i j) = true then 1 else 0

/-- A confidence-bound rule: for each hypothesis `i`, batch index `l` and revealed positive count
`k`, a pair `(lower, upper)` of real numbers. -/
abbrev ConfidenceBounds (m : ℕ) := Fin m → ℕ → ℕ → ℝ × ℝ

/-- The bounds of hypothesis `i` after batch `l`. With `s = sampleCount γ n l` entries revealed in
the order `σ i` and `k` positives among them, both endpoints equal the add-one p-value
`(1 + k) / (n + 1)` when `s = n`; otherwise the bounds are `(0, 1)` when `l = 0` and
`bounds i l k` when `l > 0`. -/
noncomputable def interval {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (i : Fin m) (l : ℕ) : ℝ × ℝ :=
  let s := sampleCount γ n l
  let k := observedCount B σ i s
  if s = n then
    let p := (1 + (k : ℝ)) / (n + 1 : ℕ)
    (p, p)
  else if l = 0 then (0, 1) else bounds i l k

structure AMTState (m : ℕ) where
  stage : Fin m → ℕ
  rank : ℕ

noncomputable def stateBounds {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : Fin m → ℝ × ℝ :=
  fun i => interval γ bounds B σ i (st.stage i)

noncomputable def uncertain {m : ℕ} (α : ℝ) (c : Fin m → ℝ × ℝ)
    (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (c i).1 ≤ α * r / m ∧ α * r / m < (c i).2

/-- The rank update from `r`: apply `k ↦ min k (numBelow lb (α * k / m))` `m + 1` times starting
at `r`, where `numBelow lb t` is the number of `i` with `lb i ≤ t`. -/
noncomputable def lowerRank {m : ℕ} (α : ℝ) (lb : Fin m → ℝ) (r : ℕ) : ℕ :=
  (fun k => min k (numBelow lb (α * k / m)))^[m + 1] r

noncomputable def amtStep {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : AMTState m := by
  classical
  let U := uncertain α (stateBounds γ bounds B σ st) st.rank
  exact if U = ∅ then st else
    let stages := fun i => if i ∈ U then min L (st.stage i + 1) else st.stage i
    let lb := fun i => (interval γ bounds B σ i (stages i)).1
    ⟨stages, lowerRank α lb st.rank⟩

/-- The AMT state after `m * L + 1` applications of `amtStep α γ L bounds B σ`, starting from
stage `0` for every hypothesis and rank `m`. -/
noncomputable def amtFinalState {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : AMTState m :=
  (amtStep α γ L bounds B σ)^[m * L + 1] ⟨fun _ => 0, m⟩

noncomputable def amtRejections {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : Finset (Fin m) :=
  let st := amtFinalState α γ L bounds B σ
  let c := stateBounds γ bounds B σ st
  Finset.univ.filter fun i => (c i).2 ≤ α * st.rank / m

/-- Benjamini–Hochberg at a level `α ∈ [0, 1]` on the add-one full-Monte-Carlo p-values: if, under
a probability law `ν` of the pool, these p-values are measurable and independent and those of the
true nulls `H0` are valid (super-uniform), then the false discovery rate is at most
`α * |H0| / m`. -/
theorem fullMonteCarlo_bh_fdr_le {m n : ℕ} (ν : Measure (SamplePool m n))
    [IsProbabilityMeasure ν] (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hp : ∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i)
    (hindep : iIndepFun (fun i B => fullMonteCarloPValue B i) ν)
    (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) :
    ∫ B, falseDiscoveryProportion H0 (bhRejections α (fullMonteCarloPValue B)) ∂ν ≤
      α * H0.card / m :=
  integral_falseDiscoveryProportion_bhRejections_le_of_isValidPValue ν
    (fun i B => fullMonteCarloPValue B i) hp hindep H0 hnull α hα₀ hα₁

/-- **Adaptive Monte Carlo multiple testing recovers the full-MC BH discoveries.**
For `m, n > 0`, a nominal level `α ∈ [0,1]`, `γ > 1` and any `δ > 0`, AMT reveals uniformly
permuted finite Boolean pools in `L ≥ 1` geometric batches with cumulative sizes
`min(n, ⌈γ⌉ + … + ⌈γ^l⌉)`, where `L ≤ ⌈log(n+1)/log γ⌉ + 1` and the `L` batches exhaust every
pool. For every fixed pool, hypothesis and batch `1 ≤ l ≤ L`, each one-sided confidence error,
`P(p_i < lower)` and `P(upper < p_i)` over the reveal order, is at most `δ/(2mL)`. The bounds
use only the hypothesis, the batch and the revealed positive count, satisfy
`0 ≤ lower ≤ upper ≤ 1`, start at `[0,1]`, and become exact at exhaustion.

Then AMT ends with no uncertain hypothesis and with its rank equal to the number of lower bounds
at most `α * rank / m`. For every fixed pool it returns exactly `bhRejections α` of the add-one
full-Monte-Carlo p-values with probability at least `1 - δ` over the reveal order; the same
bound holds for every probability law of the pool, with the reveal order independent of it, and
conditionally on every full-Monte-Carlo p-value vector of positive probability. If moreover the
full-Monte-Carlo p-values are measurable and independent under the pool law and those of the
true nulls `H0` are valid (super-uniform), the false discovery rate is at most
`α * |H0| / m + δ`.

Source: M. J. Zhang, J. Zou and D. Tse, "Adaptive Monte Carlo Multiple Testing via
Multi-Armed Bandits", PMLR 97 (ICML 2019), 7512–7522, Section 2, Algorithm 1, Section 3.1,
Theorem 1 and Remark 1, https://proceedings.mlr.press/v97/zhang19t.html;
https://doi.org/10.48550/arXiv.1902.00197. -/
public theorem_wanted amt_recovers_fullMonteCarlo_bh (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (α γ δ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ : 1 < γ) (hδ : 0 < δ)
    (L : ℕ) (hL : 0 < L)
    (hlog : L ≤ Nat.ceil (Real.log (n + 1 : ℕ) / Real.log γ) + 1)
    (hfull : sampleCount γ n L = n) (bounds : ConfidenceBounds m)
    (hordered : ∀ i l k, l ≤ L → k ≤ sampleCount γ n l →
      0 ≤ (bounds i l k).1 ∧ (bounds i l k).1 ≤ (bounds i l k).2 ∧
        (bounds i l k).2 ≤ 1)
    (hlower : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | fullMonteCarloPValue B i < (interval γ bounds B σ i l).1}
        ≤ δ / (2 * m * L))
    (hupper : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | (interval γ bounds B σ i l).2 < fullMonteCarloPValue B i}
        ≤ δ / (2 * m * L)) :
    (∀ (B : SamplePool m n) (σ : RevealOrder m n),
      let st := amtFinalState α γ L bounds B σ
      let c := stateBounds γ bounds B σ st
      uncertain α c st.rank = ∅ ∧ st.rank = numBelow (fun i => (c i).1) (α * st.rank / m)) ∧
    (∀ B : SamplePool m n,
      1 - δ ≤ (revealLaw m n).real
        {σ | amtRejections α γ L bounds B σ = bhRejections α (fullMonteCarloPValue B)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      1 - δ ≤ (ν.prod (revealLaw m n)).real
        {x | amtRejections α γ L bounds x.1 x.2 =
          bhRejections α (fullMonteCarloPValue x.1)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      ∀ p : Fin m → ℝ,
      ν {B | fullMonteCarloPValue B = p} ≠ 0 →
      1 - δ ≤ ((ν.prod (revealLaw m n))[|{x | fullMonteCarloPValue x.1 = p}]).real
        {x | amtRejections α γ L bounds x.1 x.2 = bhRejections α p}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      (∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i) →
      iIndepFun (fun i B => fullMonteCarloPValue B i) ν →
      ∀ H0 : Finset (Fin m),
      (∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) →
      ∫ x, falseDiscoveryProportion H0 (amtRejections α γ L bounds x.1 x.2)
          ∂(ν.prod (revealLaw m n)) ≤ α * H0.card / m + δ)

end WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted
