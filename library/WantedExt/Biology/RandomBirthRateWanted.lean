/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Survival in a branching process with random birth rates

The labels are finite lists of natural numbers: `[]` is the founder and `j :: u` is the
`(j + 1)`-st child of `u`. Birth times are computed along finite ancestral paths, without
requiring a bound on the rates or enumerating all events in chronological order.

## References

* [J. T. Cox and R. B. Schinazi, *A Branching Process for Virus Survival*
  (arXiv, 2011, §1, Theorem 1 and Corollary 1)][coxschinazi2011survival] (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.RandomBirthRate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

-- At each label: lifetime, unit-rate waiting time since the previous sibling's birth
-- (or the parent's birth for a first child), mutation uniform, and fresh rate.
abbrev Sample := List ℕ → ℝ × ℝ × unitInterval × ℝ

def sampleLaw (μ : Measure ℝ) : Measure Sample :=
  Measure.infinitePi fun _ : List ℕ =>
    (expMeasure 1).prod ((expMeasure 1).prod ((volume : Measure unitInterval).prod μ))

-- Record (birth time, rate), or `none` if this label is never born. A parent of rate
-- zero has no children. The founder uses only its lifetime and fresh rate.
def birth (r : ℝ) (ω : Sample) : List ℕ → Option (ℝ × ℝ)
  | [] => some (0, (ω []).2.2.2)
  | j :: u => do
    let (s, b) ← birth r ω u
    let age := PoissonProcess.arrivalTime (fun i (η : Sample) => (η (i :: u)).2.1) (j + 1) ω / b
    if 0 < b ∧ age < (ω u).1 then
      let child := ω (j :: u)
      return (s + age, if (child.2.2.1 : ℝ) < r then child.2.2.2 else b)
    else none

-- A living label witnesses positive population size even if infinitely many labels are alive.
def survival (μ : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  sampleLaw μ {ω | ∀ t : ℝ, 0 ≤ t → ∃ u s b,
    birth r ω u = some (s, b) ∧ s ≤ t ∧ t < s + (ω u).1}

def HasSupercriticalType (μ : Measure ℝ) (r : ℝ) : Prop :=
  0 < μ {b | 1 < b * (1 - r)}

def mutantIntegral (μ : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ b in {b | b * (1 - r) ≤ 1}, ENNReal.ofReal (b * r) / ENNReal.ofReal (1 - b * (1 - r)) ∂μ

/-- Let $\mu$ be a probability law absolutely continuous with respect to Lebesgue measure on
$[0,\infty)$ and let $0 \le r \le 1$. Start with one individual at time zero with rate drawn
from $\mu$. An individual of rate $b$ has a rate-one exponential lifetime and independent
Poisson births of rate $b$ before death. Each child draws a new rate from $\mu$ with
probability $r$ and otherwise inherits $b$. All lifetimes, unit-rate clocks, mutation
decisions and fresh rates are independent.

The probability of having a living individual at every real time $t \ge 0$ is positive iff
(I) $\mu\lbrace b : b(1-r)>1\rbrace>0$ or (II) the integral of $br/(1-b(1-r))$ over
$b(1-r) \le 1$ against $\mu$ exceeds one. The integral may be infinite. Division by zero
gives infinity for positive numerators and zero for $0/0$; the boundary is $\mu$-null.

For $\mu$ uniform on $[0,a]$ with $a>0$, survival has probability zero for all $r$ if
$a \le 1$ and positive probability for all $r$ if $a>2$. For $a=2$ it has probability zero
at $r=1$ and positive probability for $r<1$. For $1<a<2$ there is a threshold $c$ strictly
between $1-1/a$ and $1$: survival has positive probability by (I) below $1-1/a$ and by (II)
from $1-1/a$ inclusive up to $c$ exclusive, and probability zero at and above $c$.

Source: [J. T. Cox and R. B. Schinazi, *A Branching Process for Virus Survival*
(arXiv, 2011, §1, Theorem 1 and Corollary 1)][coxschinazi2011survival] (not read; unverified). -/
theorem_wanted survival_criterion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume.restrict (Ici 0)) :
    (∀ r ∈ Icc (0 : ℝ) 1, 0 < survival μ r ↔ HasSupercriticalType μ r ∨ 1 < mutantIntegral μ r) ∧
    ∀ a : ℝ, 0 < a → μ = ProbabilityTheory.cond volume (Icc 0 a) →
      (a ≤ 1 → ∀ r ∈ Icc (0 : ℝ) 1, survival μ r = 0) ∧
      (2 < a → ∀ r ∈ Icc (0 : ℝ) 1, 0 < survival μ r) ∧
      (a = 2 → survival μ 1 = 0 ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < survival μ r) ∧
      (a ∈ Ioo (1 : ℝ) 2 → ∃ c ∈ Ioo (1 - 1 / a) 1,
        (∀ r ∈ Ico 0 (1 - 1 / a), HasSupercriticalType μ r ∧ 0 < survival μ r) ∧
        (∀ r ∈ Ico (1 - 1 / a) c, 1 < mutantIntegral μ r ∧ 0 < survival μ r) ∧
        ∀ r ∈ Icc c 1, survival μ r = 0)

end

end WantedExt.Biology.RandomBirthRate
