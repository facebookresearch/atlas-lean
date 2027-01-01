/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sampled trees of epidemics with age-dependent removal

Lambert, Alexander and Stadler model an epidemic started by one infective at time `0` and
observed at time `t > 0` as a two-type splitting tree. Every infective transmits at constant rate
`b > 0` during its infectious period, and carries mark 1 with probability `c₁` or mark 2 with
probability `c₂ = 1 - c₁`. Given mark 1 the period has law `V₁` and ends with recovery without
sampling; given mark 2 it has law `V₂` and ends with removal together with sampling (sequencing).
The laws `V₁` and `V₂` are arbitrary probability laws on `(0, ∞]`. An infinite period never ends:
the outcome that a mark indicates occurs only when the period is finite. This file sets up the
model, the sampled tree read at time `t`, and the explicit kernels of the source's Theorem 6.3 and
likelihood of Corollary 6.4.

## The model

Infectives carry the Ulam–Harris labels of `Domains.Biology.PopulationGenetics.SplittingTree`:
`[]` is the first infective and `j :: u` is the `(j + 1)`-th infective that `u` infects. A
sample `ω : EpidemicSample` gives each label its mark (`true` for mark 2), its
infectious period and the interarrival times of its transmissions. Under `epidemicMeasure M`
the labels are independent; for each label, the mark is 2 with probability `c₂`, the
period has law `V₂` given mark 2 and `V₁` given mark 1, and the transmission interarrival
times are i.i.d. exponential of rate `b`, independent of the mark and the period. The tree is
`SplittingTree`'s tree of `toSplittingTree ω`: an infective is infected
(`SplittingTree.IsBorn`) at its birth time `SplittingTree.birthTime`, and its period is
`SplittingTree.life`. The mutation clocks of a `SplittingTree.Sample` play no role here;
`toSplittingTree` sets them to the constant sequence `1`.

## The sampled tree

A **sampled tip** (`IsSampledTip`) is an infective whose period ends with sampling at a time
`σ + V ≤ t`, where `σ` is its infection time and `V` its period; its sampling time is `σ + V`.
The source labels tips from left to right in the order of the jumping chronological contour of
the tree truncated at `t` (Lambert 2010), which visits an infective before the infectives it
infects and the infectives that one infective infects in reverse order of infection
(`ContourPrecedes`). `tipSamplingTime M ω i` is the sampling time `S_{i+1}` of the `(i + 1)`-th
tip in this order, and `coalescenceTime M ω i` the coalescence time `R_{i+2}` of the `(i + 1)`-th
and `(i + 2)`-th tips: the time at which their most recent common ancestor infected the ancestor
of the later tip (`branchToward`). Both are `none` when there is no such tip.

## Scale functions and kernels

Let `q = b c₂` (`sampledInfectionRate`) and `ψ₁(λ) = λ - b c₁ ∫ (1 - e^{-λ r}) V₁(dr)`, the
Laplace exponent of the contour of unsampled infectives. The source's `q`-scale function
`W₁^{(q)}` of `ψ₁` is the scale function (`SplittingTree.IsScaleFunction`) of the lifespan
measure `b c₁ V₁ + b c₂ δ_∞` (`killedLifespanMeasure`), whose Laplace exponent is `ψ₁(λ) - q` for
`λ ≥ 0`. With
`C(z) = q ∫_{(0,z]} W(z - u) V₂(du)` and `U(z) = 1 + ∫_0^z C(s) ds` (`convolvedScale`,
`primitiveScale`), the source's Theorem 6.3 gives the initial law `firstLaw`, the killing
probability `k(x) = U(t - x) / U(t)` (`killProb`), the probability `p = C(t) / (b U(t))` of at
least one sample (`nonemptyProb`) and the tail `transitionTailDensity` of the transitions; when
`V₂` has a density, the densities `g` (`firstDensity`) and `f` (`transitionDensity`) of its (13)
and (14) and, for the conditional likelihood when `p > 0`, the likelihood `L_S` of Corollary 6.4
(`sampledTreeLikelihood`).

## Main definitions

* `EpidemicModel`, `epidemicMeasure`: the epidemic.
* `IsSampledTip`, `ContourPrecedes`, `tipSamplingTime`, `coalescenceTime`,
  `sampledTreePathLaw`, `exactSampledTreePathLaw`: the sampled tree and the laws of its first
  sampling and coalescence times.
* `SampledTreeLaw`, `sampledChainPathLaw`, `IsLawOfSampledTree`: killed Markov chains of pairs
  of coalescence and sampling times, and what it means for one to give the law of the tree.
* `killedLifespanMeasure`, `convolvedScale`, `primitiveScale`, `killProb`, `nonemptyProb`,
  `firstLaw`, `transitionTailDensity`, `firstDensity`, `transitionDensity`,
  `sampledTreeLikelihood`: the explicit kernels and likelihood.

## References

* [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death and
  sampling with applications to epidemics* (Sections 2–4, 6)][lambert2013phylogenetic].
* A. Lambert, *The contour of splitting trees is a Lévy process*, Ann. Probab. 38 (2010),
  348–395.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Domains.Biology.PopulationGenetics
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.SampledEpidemicTree

/-! ### The model -/

/-- The **parameters of the epidemic**: the transmission rate `b > 0`, the probabilities `c₁` of
mark 1 (recovery without sampling) and `c₂ = 1 - c₁` of mark 2 (removal with sampling), the
observation time `t > 0`, and the laws `V₁` and `V₂` of the infectious period given mark 1 and given
mark 2, probability laws on `(0, ∞]`. An infinite period never ends: the outcome that a mark
indicates occurs only when the period is finite.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5)][lambert2013phylogenetic]. -/
structure EpidemicModel where
  /-- The transmission rate `b`. -/
  b : ℝ
  /-- The probability `c₁` of mark 1. -/
  c1 : ℝ
  /-- The probability `c₂` of mark 2. -/
  c2 : ℝ
  /-- The observation time `t`. -/
  t : ℝ
  /-- The law `V₁` of the infectious period given mark 1. -/
  V1 : Measure ℝ≥0∞
  /-- The law `V₂` of the infectious period given mark 2. -/
  V2 : Measure ℝ≥0∞
  /-- The transmission rate is positive. -/
  b_pos : 0 < b
  /-- `c₁` is nonnegative. -/
  c1_nonneg : 0 ≤ c1
  /-- `c₂` is nonnegative. -/
  c2_nonneg : 0 ≤ c2
  /-- The two marks exhaust the possibilities. -/
  c1_add_c2 : c1 + c2 = 1
  /-- The observation time is positive. -/
  t_pos : 0 < t
  /-- `V₁` is a probability law. -/
  V1_prob : IsProbabilityMeasure V1
  /-- `V₂` is a probability law. -/
  V2_prob : IsProbabilityMeasure V2
  /-- `V₁` puts no mass at `0`: it lives on `(0, ∞]`. -/
  V1_pos : V1 {0} = 0
  /-- `V₂` puts no mass at `0`: it lives on `(0, ∞]`. -/
  V2_pos : V2 {0} = 0

namespace EpidemicModel

attribute [instance] V1_prob V2_prob

end EpidemicModel

-- The data of one infective: its mark (`true` for mark 2) and infectious
-- period, and the interarrival times of its transmissions, counted from its infection.
@[nolint docBlame]
abbrev InfectiveData := (Bool × ℝ≥0∞) × (ℕ → ℝ)

/-- The **sample space of the epidemic**: the data of every Ulam–Harris label `u : List ℕ`, where
`[]` is the first infective and `j :: u` is the `(j + 1)`-th infective that `u` infects. Each
label carries its mark (`true` for mark 2), its infectious period and the
interarrival times of its transmissions. The source describes the epidemic as a splitting tree;
this sample space is the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5)][lambert2013phylogenetic]. -/
abbrev EpidemicSample := List ℕ → InfectiveData

/-- The **joint law of the mark and the infectious period** of an infective: mark 1 with
probability `c₁` and period law `V₁`, mark 2 with probability `c₂` and period law `V₂`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5)][lambert2013phylogenetic]. -/
def outcomePeriodLaw (M : EpidemicModel) : Measure (Bool × ℝ≥0∞) :=
  ENNReal.ofReal M.c1 • (Measure.dirac false).prod M.V1 +
    ENNReal.ofReal M.c2 • (Measure.dirac true).prod M.V2

instance isProbabilityMeasure_outcomePeriodLaw (M : EpidemicModel) :
    IsProbabilityMeasure (outcomePeriodLaw M) := by
  constructor
  have h₁ : ((Measure.dirac false).prod M.V1) univ = 1 := measure_univ
  have h₂ : ((Measure.dirac true).prod M.V2) univ = 1 := measure_univ
  simp only [outcomePeriodLaw, add_apply, smul_apply, h₁, h₂, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add M.c1_nonneg M.c2_nonneg, M.c1_add_c2, ENNReal.ofReal_one]

/-- The **law of the data of one infective**: the mark and period have law
`outcomePeriodLaw M`, and, independently of them, the transmission interarrival times are i.i.d.
exponential of rate `b`, so that the infective transmits at constant rate `b` during its period.
The exponential interarrival times are the reading here of the source's constant rate.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5)][lambert2013phylogenetic]. -/
def infectiveLaw (M : EpidemicModel) : Measure InfectiveData :=
  haveI := isProbabilityMeasure_expMeasure M.b_pos
  (outcomePeriodLaw M).prod (Measure.infinitePi fun _ : ℕ => expMeasure M.b)

instance isProbabilityMeasure_infectiveLaw (M : EpidemicModel) :
    IsProbabilityMeasure (infectiveLaw M) := by
  have := isProbabilityMeasure_expMeasure M.b_pos
  unfold infectiveLaw
  infer_instance

/-- The **law of the epidemic**: the data of the labels are independent, each with law
`infectiveLaw M`, as the source's branching property asks; the product over labels is the
reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5)][lambert2013phylogenetic]. -/
def epidemicMeasure (M : EpidemicModel) : Measure EpidemicSample :=
  Measure.infinitePi fun _ : List ℕ => infectiveLaw M

instance isProbabilityMeasure_epidemicMeasure (M : EpidemicModel) :
    IsProbabilityMeasure (epidemicMeasure M) := by
  unfold epidemicMeasure
  infer_instance

-- The splitting tree of the epidemic: each label keeps its infectious period, as its lifetime,
-- and its transmission interarrival times, as its birth interarrival times; the mutation clock
-- of `SplittingTree.Data`, unused here, is the constant sequence `1`.
@[nolint docBlame]
def toSplittingTree (ω : EpidemicSample) : SplittingTree.Sample :=
  fun u => ((ω u).1.2, (ω u).2, fun _ => 1)

/-! ### The sampled tree -/

/-- The infective `u` is a **sampled tip** by time `t`: it is infected, its period ends with
removal and sampling, and it ends at a time at most `t`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§2, pp. 4–5, and §4, p. 8)][lambert2013phylogenetic].
-/
def IsSampledTip (M : EpidemicModel) (ω : EpidemicSample) (u : List ℕ) : Prop :=
  SplittingTree.IsBorn (toSplittingTree ω) u ∧ (ω u).1.1 = true ∧
    SplittingTree.life (toSplittingTree ω) u ≠ ⊤ ∧
    SplittingTree.birthTime (toSplittingTree ω) u +
      (SplittingTree.life (toSplittingTree ω) u).toReal ≤ M.t

-- The time at which the infective `u` is sampled or removed: its infection time plus its
-- infectious period, when that period is finite. For an infinite period `toReal` is `0`, and the
-- value is the infection time.
@[nolint docBlame]
def infectiveSamplingTime (ω : EpidemicSample) (u : List ℕ) : ℝ :=
  SplittingTree.birthTime (toSplittingTree ω) u + (SplittingTree.life (toSplittingTree ω) u).toReal

/-- `u` **precedes** `v` in the order of the contour of the tree: reading both labels from the
first infective, `u` is an ancestor of `v`, or at the first generation where they differ, `u`
descends from an infective infected later than the one `v` descends from. This is the order in
which the jumping chronological contour visits the infectives, which slips back from the end of
an infective's period and jumps to each infective it infected as it reaches that infection: the
source's left-to-right order. Its encoding on labels is the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§3, pp. 6–7, and §4, p. 8)][lambert2013phylogenetic].
-/
def ContourPrecedes (u v : List ℕ) : Prop :=
  List.Lex (fun i j : ℕ => j < i) u.reverse v.reverse

-- `u` is the `(i + 1)`-th sampled tip in contour order: it is a sampled tip and exactly `i`
-- sampled tips precede it.
@[nolint docBlame]
def IsTipNumber (M : EpidemicModel) (ω : EpidemicSample) (i : ℕ) (u : List ℕ) : Prop :=
  IsSampledTip M ω u ∧ {v | IsSampledTip M ω v ∧ ContourPrecedes v u}.encard = i

-- The `(i + 1)`-th sampled tip in contour order, or `none` if there is none.
@[nolint docBlame]
def sampledTip (M : EpidemicModel) (ω : EpidemicSample) (i : ℕ) : Option (List ℕ) := by
  classical
  exact if h : ∃ u, IsTipNumber M ω i u then some h.choose else none

/-- The **sampling time `S_{i+1}`** of the `(i + 1)`-th sampled tip in contour order, or `none`
if there is none.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def tipSamplingTime (M : EpidemicModel) (ω : EpidemicSample) (i : ℕ) : Option ℝ :=
  (sampledTip M ω i).map (infectiveSamplingTime ω)

-- The number of generations from `v` up to its most recent ancestor-or-self that is also an
-- ancestor-or-self of `u`: the least `k` such that `v.drop k` is a suffix of `u`.
@[nolint docBlame]
def mrcaDepth (u v : List ℕ) : ℕ := by
  classical
  exact Nat.find (⟨v.length, by simp⟩ : ∃ k, v.drop k <:+ u)

/-- The **ancestor-or-self of `v` that the most recent common ancestor of `u` and `v` infected**.
When `v` is neither `u` nor an ancestor of `u`, as for two consecutive sampled tips, this is a
child of the most recent common ancestor; its infection time is the source's coalescence time of
`u` and `v`. Its encoding on labels is the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def branchToward (u v : List ℕ) : List ℕ := v.drop (mrcaDepth u v - 1)

/-- The **coalescence time `R_{i+2}`** of the `(i + 1)`-th and `(i + 2)`-th sampled tips: the
time at which their most recent common ancestor infected the ancestor-or-self of the later tip,
or `none` if either tip is missing.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def coalescenceTime (M : EpidemicModel) (ω : EpidemicSample) (i : ℕ) : Option ℝ :=
  match sampledTip M ω i, sampledTip M ω (i + 1) with
  | some u, some v => some (SplittingTree.birthTime (toSplittingTree ω) (branchToward u v))
  | _, _ => none

-- A path of `n + 1` sampled tips: their sampling times `S₁, …, S_{n+1}` and the `n` coalescence
-- times `R₂, …, R_{n+1}` between consecutive tips.
@[nolint docBlame]
abbrev SampledPath (n : ℕ) := (Fin (n + 1) → ℝ) × (Fin n → ℝ)

/-- The **first `n + 1` sampling times and `n` coalescence times** of the sampled tree, with `0`
in place of a missing value. The path, and the value `0`, are the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def sampledTreePath (M : EpidemicModel) (n : ℕ) (ω : EpidemicSample) : SampledPath n :=
  (fun i => (tipSamplingTime M ω i).getD 0, fun i => (coalescenceTime M ω i).getD 0)

/-- The **law of the first `n + 1` sampled tips** (a subprobability law): the law of
`sampledTreePath M n` on the event that there are at least `n + 1` sampled tips. The measure is
the reading here of the law of `S₁, (R₂, S₂), …, (R_{n+1}, S_{n+1})`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def sampledTreePathLaw (M : EpidemicModel) (n : ℕ) : Measure (SampledPath n) :=
  ((epidemicMeasure M).restrict {ω | (tipSamplingTime M ω n).isSome}).map (sampledTreePath M n)

/-- The **law of a sampled tree with exactly `n + 1` tips** (a subprobability law): the law of
`sampledTreePath M n` on the event that there are exactly `n + 1` sampled tips. The measure is
the reading here of the law of a tree with `n + 1` tips, which Corollary 6.4 gives by its
likelihood.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8, and Corollary 6.4, p.
15)][lambert2013phylogenetic]. -/
def exactSampledTreePathLaw (M : EpidemicModel) (n : ℕ) : Measure (SampledPath n) :=
  ((epidemicMeasure M).restrict
    {ω | (tipSamplingTime M ω n).isSome ∧ (tipSamplingTime M ω (n + 1)).isNone}).map
      (sampledTreePath M n)

/-! ### Killed Markov chains of coalescence and sampling times -/

/-- A **killed Markov chain of coalescence and sampling times** whose transitions depend only on
the last sampling time: `first` is the subprobability law of `S₁`, and `step x` the
subprobability law of the next pair `(R, S)` after a sampling time `x`; the missing mass of
`step x` is the probability that the chain is killed at `x`. The source's killed Markov chain has
a sub-probability kernel whose missing mass is its killing probability; this encoding is the
reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
structure SampledTreeLaw where
  /-- The subprobability law of the first sampling time. -/
  first : Measure ℝ
  /-- The subprobability law of the next coalescence and sampling times after a sample at `x`. -/
  step : ℝ → Measure (ℝ × ℝ)
  /-- The initial law has mass at most one. -/
  first_le_one : first univ ≤ 1
  /-- Each transition law has mass at most one. -/
  step_le_one : ∀ x, step x univ ≤ 1
  /-- The transitions are measurable in the last sampling time. -/
  measurable_step : ∀ A, MeasurableSet A → Measurable fun x => step x A

/-- The **law of the first `n + 1` states** of the killed Markov chain `L` (a subprobability
law): `S₁` has law `L.first`, and each next pair `(R, S)` has law `L.step x` after a sampling
time `x`. The construction is the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8)][lambert2013phylogenetic]. -/
def sampledChainPathLaw (L : SampledTreeLaw) : (n : ℕ) → Measure (SampledPath n)
  | 0 => L.first.map fun z => (fun _ => z, fun i => i.elim0)
  | n + 1 => (sampledChainPathLaw L n).bind fun p =>
      (L.step (p.1 (Fin.last n))).map fun rs =>
        (Fin.snoc (α := fun _ => ℝ) p.1 rs.2, Fin.snoc (α := fun _ => ℝ) p.2 rs.1)

/-- The killed Markov chain `L` **gives the law of the sampled tree**: for every `n`, the law of
the first `n + 1` sampled tips is the law of the first `n + 1` states of `L`. That is, the
sequence `S₁, (R₂, S₂), (R₃, S₃), …` is a killed Markov chain with initial law `L.first` and
transitions `L.step`. The formulation by finite-dimensional laws is the reading here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8, and Theorem 6.3, p.
13)][lambert2013phylogenetic]. -/
def IsLawOfSampledTree (M : EpidemicModel) (L : SampledTreeLaw) : Prop :=
  ∀ n, sampledTreePathLaw M n = sampledChainPathLaw L n

/-! ### Scale functions and the kernels

The formulas below are defined for every function `W : ℝ → ℝ`. They have the readings as
probabilities, laws and densities given in the docstrings when `W` is the scale function of
`killedLifespanMeasure M`, that is under
`SplittingTree.IsScaleFunction (killedLifespanMeasure M) W`, for times in the stated ranges; the
density formulas (13), (14) and the likelihood also need `V₂` to put no mass at `∞` and to have a
density, and conditioning on at least one sample needs `p > 0`. -/

/-- The **rate `q = b c₂`** at which an infective infects infectives marked type 2, including those
with an infinite period, which are never sampled: the rate of the marked jumps of the contour.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 9, and §6, p. 13)][lambert2013phylogenetic]. -/
def sampledInfectionRate (M : EpidemicModel) : ℝ := M.b * M.c2

/-- The **lifespan measure `b c₁ V₁ + b c₂ δ_∞`**. For `λ ≥ 0` its `SplittingTree.laplaceExponent`
is `ψ₁(λ) - q`, where `ψ₁(λ) = λ - b c₁ ∫ (1 - e^{-λ r}) V₁(dr)` is the source's Laplace exponent of
the contour of unsampled infectives and `q = b c₂`, so a scale function of it in the sense of
`SplittingTree.IsScaleFunction` is the source's `q`-scale function `W₁^{(q)}` of `ψ₁`, with
Laplace transform `1 / (ψ₁(λ) - q)` for `λ` above the largest root of `ψ₁ - q` (the source's (5)).
The measure, and this identification, are derived here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((1) and (5), pp. 11–12, and §6, p.
13)][lambert2013phylogenetic]. -/
def killedLifespanMeasure (M : EpidemicModel) : Measure ℝ≥0∞ :=
  ENNReal.ofReal (M.b * M.c1) • M.V1 + ENNReal.ofReal (M.b * M.c2) • Measure.dirac ⊤

/-- `C₁^{(q)}(z) = q ∫_{(0, z]} W(z - u) V₂(du)`, for `q = b c₂`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((8), p. 13)][lambert2013phylogenetic]. -/
def convolvedScale (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  sampledInfectionRate M * ∫ r in Ioc 0 (ENNReal.ofReal z), W (z - r.toReal) ∂M.V2

/-- `U₁^{(q)}(z) = 1 + ∫_0^z C₁^{(q)}(s) ds`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((9), p. 13)][lambert2013phylogenetic]. -/
def primitiveScale (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..z, convolvedScale M W s

/-- The **killing probability** `k(x) = U(t - x) / U(t)` of the chain after a sample at time
`x ∈ (0, t]`, when `W` is the scale function of `killedLifespanMeasure M`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3 and (10), p.
14)][lambert2013phylogenetic]. -/
def killProb (M : EpidemicModel) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  primitiveScale M W (M.t - x) / primitiveScale M W M.t

/-- The **probability `p = C(t) / (b U(t))` that at least one infective is sampled by time
`t`**, when `W` is the scale function of `killedLifespanMeasure M`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3 and (11), p.
14)][lambert2013phylogenetic]. -/
def nonemptyProb (M : EpidemicModel) (W : ℝ → ℝ) : ℝ :=
  convolvedScale M W M.t / (M.b * primitiveScale M W M.t)

-- The density of the correction term in the law of `S₁` in Theorem 6.3:
-- `c₂ ∫_{(0, z]} W'(z - u) V₂(du) - C(z) C(t) / (b U(t))`, with `W'` the derivative `deriv W`. When
-- `V₂` has a density, the absolutely continuous part of the law also contains `c₂` times that
-- density; this additional term may vanish on `(0, t]`.
@[nolint docBlame]
def firstAbsContDensity (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  M.c2 * ∫ r in Ioc 0 (ENNReal.ofReal z), deriv W (z - r.toReal) ∂M.V2 -
    convolvedScale M W z * convolvedScale M W M.t / (M.b * primitiveScale M W M.t)

/-- The **initial law of Theorem 6.3**, a subprobability law on `(0, t]` when `W` is the scale
function of `killedLifespanMeasure M`:
`P(S₁ ∈ dz) = c₂ P(V₂ ∈ dz) + (c₂ ∫_{(0, z]} W'(z - u) V₂(du) - C(z) C(t) / (b U(t))) dz`, with
`W'` the derivative `deriv W`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3, p. 13)][lambert2013phylogenetic]. -/
def firstLaw (M : EpidemicModel) (W : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal M.c2 • (M.V2.restrict (Ioc 0 (ENNReal.ofReal M.t))).map ENNReal.toReal +
    (volume.restrict (Ioc 0 M.t)).withDensity
      fun z => ENNReal.ofReal (firstAbsContDensity M W z)

/-- The **density in `z` of `Pₓ(R > y, S ∈ dz)`** in Theorem 6.3, for `x ∈ (0, t]`, `y ∈ [0, x)` and
`z ∈ (y, t)`, when `W` is the scale function of `killedLifespanMeasure M`:
`C(z - y) U(t - x) / U(t - y) - 1_{z ≥ x} C(z - x)`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3, p. 13)][lambert2013phylogenetic]. -/
def transitionTailDensity (M : EpidemicModel) (W : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  convolvedScale M W (z - y) * primitiveScale M W (M.t - x) / primitiveScale M W (M.t - y) -
    if x ≤ z then convolvedScale M W (z - x) else 0

/-- The **density `g` of `S₁`** on `(0, t]`, when `W` is the scale function of
`killedLifespanMeasure M` and `V₂` puts no mass at `∞` and has a density:
`g(z) = b⁻¹ (C'(z) - C(z) C(t) / U(t))`, with `C'` the derivative `deriv C`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((13), p. 14)][lambert2013phylogenetic]. -/
def firstDensity (M : EpidemicModel) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv (convolvedScale M W) z -
    convolvedScale M W z * convolvedScale M W M.t / primitiveScale M W M.t) / M.b

/-- The **density `f(x; y, z)` of the transitions** for `x ∈ (0, t]`, `0 ≤ y < min x z` and `z < t`,
when `W` is the scale function of `killedLifespanMeasure M` and `V₂` puts no mass at `∞` and has a
density: `U(t - x) / U(t - y) (C'(z - y) - C(z - y) C(t - y) / U(t - y))`, with `C'` the derivative
`deriv C`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((14), p. 14)][lambert2013phylogenetic]. -/
def transitionDensity (M : EpidemicModel) (W : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  primitiveScale M W (M.t - x) / primitiveScale M W (M.t - y) *
    (deriv (convolvedScale M W) (z - y) -
      convolvedScale M W (z - y) * convolvedScale M W (M.t - y) / primitiveScale M W (M.t - y))

/-- The **measure with density `g` on `(0, t]`**, the law of `S₁` under the assumptions of
`firstDensity`. The measure is the reading here of the source's statement that `S₁` has density `g`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* ((13), p. 14)][lambert2013phylogenetic]. -/
def firstDensityLaw (M : EpidemicModel) (W : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 M.t)).withDensity fun z => ENNReal.ofReal (firstDensity M W z)

/-- The **measure with density `f(x; ·, ·)` on `{(y, z) | 0 ≤ y < min x z, z < t}`**, the law of a
transition under the assumptions of `transitionDensity`. The measure, and its support, are the
reading here of the source's statement that the transitions have density `f`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3, p. 13, and (14), p.
14)][lambert2013phylogenetic]. -/
def transitionDensityLaw (M : EpidemicModel) (W : ℝ → ℝ) (x : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < min x p.2 ∧ p.2 < M.t}).withDensity
    fun p => ENNReal.ofReal (transitionDensity M W x p.1 p.2)

/-- A **valid path of `n + 1` sampled tips**: sampling times in `(0, t]`, and each coalescence
time nonnegative and earlier than the two sampling times it separates. The set is the reading
here of the source's oriented trees with coalescence and sampling times.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (§4, p. 8, and Corollary 6.4, p.
15)][lambert2013phylogenetic]. -/
def IsValidSampledPath (M : EpidemicModel) (n : ℕ) (p : SampledPath n) : Prop :=
  (∀ i, p.1 i ∈ Ioc 0 M.t) ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i < min (p.1 i.castSucc) (p.1 i.succ)

/-- The **likelihood `L_S` of an oriented sampled tree** with sampling times `z₁, …, z_{n+1}` and
coalescence times `y₂, …, y_{n+1}`, conditional on at least one sample:
`g(z₁) k(z_{n+1}) / p · ∏ f(z_{i-1}; y_i, z_i)`. This reading is for valid paths and needs `p > 0`
and the assumptions of `firstDensity` and `transitionDensity`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Corollary 6.4, p. 15)][lambert2013phylogenetic]. -/
def sampledTreeLikelihood (M : EpidemicModel) (W : ℝ → ℝ) {n : ℕ} (z : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  firstDensity M W (z 0) * killProb M W (z (Fin.last n)) / nonemptyProb M W *
    ∏ i, transitionDensity M W (z i.castSucc) (y i) (z i.succ)

/-- The **measure with density `L_S`** on the valid paths of `n + 1` sampled tips. The measure is
the reading here of the source's likelihood, under the assumptions of `sampledTreeLikelihood`.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Corollary 6.4, p. 15)][lambert2013phylogenetic]. -/
def sampledTreeDensityLaw (M : EpidemicModel) (W : ℝ → ℝ) (n : ℕ) : Measure (SampledPath n) :=
  (volume.restrict {p | IsValidSampledPath M n p}).withDensity
    fun p => ENNReal.ofReal (sampledTreeLikelihood M W p.1 p.2)

end Domains.Biology.Epidemiology.SampledEpidemicTree
