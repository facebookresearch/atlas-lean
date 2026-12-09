/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.RarefiedReference
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional inference for rarefied reference counts

The conditional binomial identity and the level bound are expressed as joint probabilities on
strata, so neither divides by the probability of a possibly impossible event.

## References

* [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional counts
data, with application to microbiome studies* (Ann. Appl. Stat. 16(4), 2022, pp.
2648–2671)][brill2022differential].
* [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional counts
data, with application to microbiome studies* (arXiv v5, §§2–3 and Appendix
A)][brill2020differentialv5]. Section and result numbers follow this version.
-/

namespace Domains.Biology.Omics.RarefiedReference

open Finset MeasureTheory ProbabilityTheory

/-- **Conditional binomial law of the rarefied target count.** Let counts have the
multinomial law at depth `n` and categorical law `p` on a finite set, with positive augmented
mass. For `d ≤ t`, the joint mass of augmented total `t` and `k` target hits in a uniform
size-`d` draw equals the mass of that stratum times the binomial mass at `k` with `d` trials
and success probability `c.targetShare p`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (Appendix A, Lemma
1)][brill2020differentialv5], written without dividing by the stratum mass. -/
theorem_wanted conditionalRarefiedCount {C : Type*} [Fintype C] [DecidableEq C]
    (c : Contrast C) (p : PMF C) (hpos : 0 < setMass c.augmented p)
    (n t d k : ℕ) (hd : d ≤ t) :
    let mass := multinomialReal n (fun a ↦ (p a).toReal)
    (∑ x ∈ piAntidiag univ n, if c.total x = t then
      mass x * hypergeometricReal t (x c.target) d k else 0) =
      (∑ x ∈ piAntidiag univ n, if c.total x = t then mass x else 0) *
        (binomial d (c.targetShare p)).real {k}

/-- **Mean of a count normalized by the observed total.** Fix a categorical law `p` on a
finite set with positive augmented mass and any conditional depth law `ν` at this `p`.
For multinomial counts `X` at that depth, the expectation of
`X_target / max(1, augmented total)` equals the population target share times the probability
that the augmented total is positive.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (§3.1, Proposition
2)][brill2020differentialv5]. -/
theorem_wanted meanNormalizedCount {C : Type*} [Fintype C] [DecidableEq C]
    (c : Contrast C) (p : PMF C) (hpos : 0 < setMass c.augmented p) (ν : PMF ℕ) :
    let mass n := multinomialReal n (fun a ↦ (p a).toReal)
    (∑' n, (ν n).toReal * ∑ x ∈ piAntidiag univ n,
      mass n x * ((x c.target : ℝ) / max 1 (c.total x))) =
      (c.targetShare p : ℝ) * ∑' n, (ν n).toReal * ∑ x ∈ piAntidiag univ n,
        if 0 < c.total x then mass n x else 0

/-- **Level on an eligible stratum.** Take finitely many nonempty-indexed i.i.d. latent
rows of probability law `μ` with measurable cell masses, original depth and trait; given each
row, sample its multinomial counts independently. Assume `IsReference` (Definition 2.1), and
`JointNull`: the full augmented composition is independent of the tuple of trait, depth and
augmented mass. Let `0 ≤ α ≤ 1` and suppose the rule is measurable in the traits at each
response and `OrbitCalibrated` at `α` on every permutation orbit at fixed traits. Fix a total
vector `t` with positive minimum and a measurable trait event `B`. On the stratum with totals
`t`, independently subsample each row's target-plus-reference reads uniformly without replacement
to the smallest total in `t`, as in `testProbability`. Let `z` be the resulting target counts and
`labels` the trait vector. The joint probability that the totals equal `t`, `labels ∈ B`, and
`reject z labels = true` is at most `α` times the probability of totals `t` and traits in `B`.

Source: [B. Brill, A. Amir and R. Heller, *Testing for differential abundance in compositional
counts data, with application to microbiome studies* (Definition 2.1; equation (2.2); §3.1,
Proposition 1)][brill2020differentialv5] gives a level bound under (2.2). It does not prove this
stratum-wise inequality, which (2.2) alone does not imply. Here `JointNull` supplies a sufficient
strengthening. -/
theorem_wanted rarefiedReferenceTest_level {I C Ω T : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype C] [DecidableEq C] [MeasurableSpace Ω] [MeasurableSpace T]
    (c : Contrast C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → PMF C) (n : Ω → ℕ) (y : Ω → T)
    (hp : ∀ a, Measurable (fun w ↦ (p w a).toReal)) (hn : Measurable n) (hy : Measurable y)
    (href : c.IsReference μ p y) (hjoint : c.JointNull μ p y n)
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) (reject : (I → ℕ) → (I → T) → Bool)
    (hr : ∀ z, Measurable (reject z)) (hcal : OrbitCalibrated reject α)
    (t : I → ℕ) (ht : 0 < commonDepth t) (B : Set (I → T)) (hB : MeasurableSet B) :
    let sample := Measure.pi (fun _ : I ↦ μ)
    let event := {w : I → Ω | (y ∘ w) ∈ B}
    let weights (w : I → Ω) (x : I → C → ℕ) :=
      ∏ i, multinomialReal (n (w i)) (fun a ↦ (p (w i) a).toReal) (x i)
    let matrices (w : I → Ω) := Fintype.piFinset fun i ↦ piAntidiag (univ : Finset C) (n (w i))
    (∫ w in event, ∑ x ∈ matrices w, if (fun i ↦ c.total (x i)) = t then
      weights w x * (((c.testProbability x (y ∘ w) reject).getD 0 : ℚ) : ℝ) else 0 ∂sample) ≤
      α * ∫ w in event, ∑ x ∈ matrices w, if (fun i ↦ c.total (x i)) = t then
        weights w x else 0 ∂sample

end Domains.Biology.Omics.RarefiedReference
