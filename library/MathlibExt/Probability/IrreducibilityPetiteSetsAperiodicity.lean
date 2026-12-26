/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.MarkovChainConstruction

/-!
# Irreducibility, petite sets and aperiodicity of a Markov kernel

For a Markov kernel `P` on a measurable space `X`, this module bundles the stability notions of
Meyn and Tweedie: the probability `L(x, A)` of visiting `A` after time zero, `φ`-irreducibility,
maximal irreducibility measures and `ψ`-irreducibility, positive sets, small and petite sets,
cycles, the period and aperiodicity, invariant probabilities, positive recurrence, the drift of a
function `V : X → [1, ∞]` and the return time to a measurable set.

## Main definitions

* `MarkovChain.DriftFunction`: the measurable functions `V : X → [1, ∞]`.
* `MarkovChain.IrreducibilityPetiteSetsAperiodicity`: a bundle of these notions.
* `MarkovChain.irreducibilityPetiteSetsAperiodicity`: the bundle of a Markov kernel, with the
  formula of each notion.

## Implementation notes

Each notion is defined by the right-hand side of its formula, so every formula holds by
definition. The path measure is `markovChainMeasure` of
`MathlibExt.Probability.MarkovChainConstruction`, and the return time is Mathlib's `hittingAfter`.

## References

* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability* (§4.2.1, p. 89; §5.4,
  p. 121; Theorem 15.0.1, p. 358)][meyn2005markov]
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.MarkovChainConstruction

namespace MarkovChain

/-- **Drift functions.** For a measurable space $X$, a drift function is a measurable function
$V : X \to [1, \infty]$.

Source: introduced here, as the domain of the drift of a Markov kernel. The geometric drift
condition of [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*
(Theorem 15.0.1 (iii), (15.3), p. 358)][meyn2005markov] takes such a function $V \ge 1$. -/
abbrev DriftFunction (X : Type*) [MeasurableSpace X] :=
  {V : X → ℝ≥0∞ // Measurable V ∧ ∀ x, 1 ≤ V x}

/-- **Bundle of stability notions of a Markov chain.** For a measurable space $X$, a bundle
gives a hitting probability $L(x, A) \in [0, \infty]$ for each state $x$ and set $A$; predicates on
measures on $X$ for $\varphi$-irreducibility, maximal irreducibility, $\psi$-irreducibility,
aperiodicity, invariant probabilities and positive recurrence; a family of positive sets for each
measure; predicates for small and petite sets and for cycles $(D_0, \dots, D_{d-1})$ of each length
$d$; a period predicate; a drift, an optional extended real, for each drift function and state; and
a return time in $\mathbb{N} \cup \{\infty\}$ for each measurable set and path.

Source: introduced here, to carry notions of [S. P. Meyn and R. L. Tweedie, *Markov Chains and
Stochastic Stability* (§4.2.1, p. 89; §5.4, p. 121; Theorem 15.0.1, p. 358)][meyn2005markov]:
$\varphi$-irreducibility through $L(x, A)$ (p. 89), cycles and the period (p. 121), and the petite
sets, positive sets, invariant probabilities, return times and drift that the geometric ergodic
theorem uses (p. 358). The bundle of a Markov kernel fixes the formula of each field. -/
structure IrreducibilityPetiteSetsAperiodicity (X : Type*) [MeasurableSpace X] where
  /-- The hitting probability $L(x, A)$. -/
  hittingProbability : X → Set X → ℝ≥0∞
  /-- The $\varphi$-irreducibility predicate on measures. -/
  phiIrreducible : Measure X → Prop
  /-- The maximal irreducibility measures. -/
  maximalIrreducibilityMeasure : Measure X → Prop
  /-- The $\psi$-irreducibility predicate on measures. -/
  psiIrreducible : Measure X → Prop
  /-- The positive sets of a measure. -/
  positiveSets : Measure X → Set (Set X)
  /-- The $\nu$-small sets. -/
  small : Measure X → Set X → Prop
  /-- The $\nu$-petite sets. -/
  petite : Measure X → Set X → Prop
  /-- The cycles $(D_0, \dots, D_{d-1})$ of length $d$. -/
  cycle : Measure X → (d : ℕ) → (Fin d → Set X) → Prop
  /-- The period predicate. -/
  period : Measure X → ℕ → Prop
  /-- The aperiodicity predicate. -/
  aperiodic : Measure X → Prop
  /-- The invariant probabilities. -/
  invariantProbability : Measure X → Prop
  /-- The positive recurrence predicate. -/
  positiveRecurrent : Measure X → Prop
  /-- The drift of a drift function at a state, with no value for an undefined difference. -/
  drift : DriftFunction X → X → Option EReal
  /-- The return time to a measurable set along a path. -/
  returnTime : {C : Set X // MeasurableSet C} → (ℕ → X) → WithTop ℕ

/-- **Irreducibility, petite sets and aperiodicity.** For a Markov kernel `P`, the
bundled definitions have the formulas below: `L(x, A)` is the probability of a visit
at some time `n ≥ 1`; nonzero `φ` is an irreducibility measure exactly when every
measurable `φ`-positive set has positive `L(x, A)` from every `x`. A maximal measure
`ψ` is a probability irreducibility measure for which nonzero `φ'` is irreducible
exactly when `φ' ≪ ψ`; `ψ`-irreducibility also requires an irreducibility measure
to exist, and the positive sets are the measurable `ψ`-positive sets.

A measurable set is `ν`-small when `ν ≠ 0` and `ν ≤ P^m(x, ·)` on the set for some
`m ≥ 1`, and `ν`-petite when `ν ≠ 0` and `ν ≤ ∑ n, a(n) P^n(x, ·)` there for some
probability mass function on `ℕ`. For a `ψ`-irreducible chain (the cycle predicate
requires `ψ`-irreducibility), cycles have positive length, disjoint measurable sets,
cyclic transitions of probability one, and a `ψ`-full union. The period predicate
says its argument is the greatest cycle length; aperiodicity means it holds at one.
Both predicates therefore require `ψ`-irreducibility. This defines the period
without asserting maximal-cycle existence.

Invariant probabilities satisfy `π.bind P = π`; positive recurrence means
`ψ`-irreducibility and existence of an invariant probability. For measurable
`V : X → [1, ∞]`, drift is the signed extended difference `∫ P(x, dy) V(y) - V(x)`,
represented by `none` only for `∞ - ∞`. Return time is the first visit at time
`n ≥ 1`, with value `⊤` if there is no visit. All set predicates require
measurability. Cyclic indices use `Fin d`, starting at zero.

Source: S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*,
Springer, 1993, https://doi.org/10.1007/978-1-4471-3267-7, authors' September 2005
online edition http://probability.ca/MT, §4.2, §§5.2 and 5.5.2, §5.4.3,
and Chapters 10 and 14–15. -/
noncomputable def irreducibilityPetiteSetsAperiodicity (X : Type*) [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] :
    {N : IrreducibilityPetiteSetsAperiodicity X //
      (∀ x A, N.hittingProbability x A =
        markovChainMeasure P (Measure.dirac x)
          {ω | ∃ n : ℕ, 1 ≤ n ∧ ω n ∈ A}) ∧
      (∀ φ, N.phiIrreducible φ ↔ φ ≠ 0 ∧
        ∀ A, MeasurableSet A → 0 < φ A → ∀ x, 0 < N.hittingProbability x A) ∧
      (∀ ψ, N.maximalIrreducibilityMeasure ψ ↔ IsProbabilityMeasure ψ ∧
        N.phiIrreducible ψ ∧
        ∀ φ', φ' ≠ 0 → (N.phiIrreducible φ' ↔ φ'.AbsolutelyContinuous ψ)) ∧
      (∀ ψ, N.psiIrreducible ψ ↔
        (∃ φ, N.phiIrreducible φ) ∧ N.maximalIrreducibilityMeasure ψ) ∧
      (∀ ψ, N.positiveSets ψ = {A | MeasurableSet A ∧ 0 < ψ A}) ∧
      (∀ ν C, N.small ν C ↔ MeasurableSet C ∧ ν ≠ 0 ∧
        ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ C, ν ≤ (P ^ m) x) ∧
      (∀ ν C, N.petite ν C ↔ MeasurableSet C ∧ ν ≠ 0 ∧
        ∃ a : PMF ℕ, ∀ x ∈ C, ν ≤ Measure.sum (fun n => a n • (P ^ n) x)) ∧
      (∀ ψ d D, N.cycle ψ d D ↔ N.psiIrreducible ψ ∧ 0 < d ∧
        (∀ i, MeasurableSet (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
        (∀ i x, x ∈ D i →
          P x (D ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1) ∧
        ψ (⋃ i, D i)ᶜ = 0) ∧
      (∀ ψ d, N.period ψ d ↔ IsGreatest {e : ℕ | ∃ D, N.cycle ψ e D} d) ∧
      (∀ ψ, N.aperiodic ψ ↔ N.period ψ 1) ∧
      (∀ π, N.invariantProbability π ↔ IsProbabilityMeasure π ∧ Kernel.Invariant P π) ∧
      (∀ ψ, N.positiveRecurrent ψ ↔ N.psiIrreducible ψ ∧
        ∃ π, N.invariantProbability π) ∧
      (∀ V x, N.drift V x =
        if (∫⁻ y, V.val y ∂P x) = ∞ ∧ V.val x = ∞ then none
        else some (((∫⁻ y, V.val y ∂P x) : EReal) - (V.val x : EReal))) ∧
      (∀ C, N.returnTime C =
        hittingAfter (fun n (ω : ℕ → X) => ω n) C.val 1)}
    :=
  let L : X → Set X → ℝ≥0∞ := fun x A =>
    markovChainMeasure P (Measure.dirac x) {ω | ∃ n : ℕ, 1 ≤ n ∧ ω n ∈ A}
  let phi : Measure X → Prop := fun φ => φ ≠ 0 ∧
    ∀ A, MeasurableSet A → 0 < φ A → ∀ x, 0 < L x A
  let maximal : Measure X → Prop := fun ψ => IsProbabilityMeasure ψ ∧ phi ψ ∧
    ∀ φ', φ' ≠ 0 → (phi φ' ↔ φ'.AbsolutelyContinuous ψ)
  let psi : Measure X → Prop := fun ψ => (∃ φ, phi φ) ∧ maximal ψ
  let cyc : Measure X → (d : ℕ) → (Fin d → Set X) → Prop := fun ψ d D => psi ψ ∧ 0 < d ∧
    (∀ i, MeasurableSet (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
    (∀ i x, x ∈ D i →
      P x (D ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = 1) ∧
    ψ (⋃ i, D i)ᶜ = 0
  let per : Measure X → ℕ → Prop := fun ψ d => IsGreatest {e : ℕ | ∃ D, cyc ψ e D} d
  let inv : Measure X → Prop := fun π => IsProbabilityMeasure π ∧ Kernel.Invariant P π
  ⟨{ hittingProbability := L
     phiIrreducible := phi
     maximalIrreducibilityMeasure := maximal
     psiIrreducible := psi
     positiveSets := fun ψ => {A | MeasurableSet A ∧ 0 < ψ A}
     small := fun ν C => MeasurableSet C ∧ ν ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ C, ν ≤ (P ^ m) x
     petite := fun ν C => MeasurableSet C ∧ ν ≠ 0 ∧
       ∃ a : PMF ℕ, ∀ x ∈ C, ν ≤ Measure.sum (fun n => a n • (P ^ n) x)
     cycle := cyc
     period := per
     aperiodic := fun ψ => per ψ 1
     invariantProbability := inv
     positiveRecurrent := fun ψ => psi ψ ∧ ∃ π, inv π
     drift := fun V x =>
       if (∫⁻ y, V.val y ∂P x) = ∞ ∧ V.val x = ∞ then none
       else some (((∫⁻ y, V.val y ∂P x) : EReal) - (V.val x : EReal))
     returnTime := fun C => hittingAfter (fun n (ω : ℕ → X) => ω n) C.val 1 },
    fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => rfl, fun _ => rfl⟩


end MarkovChain
