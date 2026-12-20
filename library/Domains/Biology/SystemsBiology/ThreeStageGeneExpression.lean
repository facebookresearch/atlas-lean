/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Process.PoissonPointProcess

/-!
# Three-stage gene expression with general lifetimes

Use a stationary two-state chain for the gene. Mark each potential transcription with both a
lifetime and an independent process of potential translations. Only the gene at transcription
and the transcript's lifetime determine which of those events actually occur.

## References

* [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
  Process Approach* (arXiv, 2012, §2, Propositions 1 and 3 and Theorem 1)
  (not read; unverified)][fromion2012stochastic].
-/

public section

noncomputable section

open MeasureTheory Set MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal NNReal

namespace ThreeStageGeneExpression

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A stationary gene with activation and inactivation rates $a,b\ge 0$, $a+b>0$.
The process is jointly measurable, with `true` denoting activity. Its active probability is
$\delta=a/(a+b)$ at every time. Given the whole history up to $s$, the probability of activity
at $t\ge s$ is $\delta+(Y(s)-\delta)e^{-(a+b)(t-s)}$, identifying the states with zero and one.
The transition rule is integrated over each past event, including those of probability zero.

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, §2, model) (not read; unverified)][fromion2012stochastic]. -/
def IsStationaryGene (μ : ProbabilityMeasure Ω) (Y : ℝ → Ω → Bool) (a b : ℝ≥0) : Prop :=
  let Λ : ℝ := a + (b : ℝ)
  let δ : ℝ := a / Λ
  let prob := (μ : Measure Ω).real
  0 < Λ ∧ Measurable (Function.uncurry Y) ∧ (∀ t, prob {ω | Y t ω} = δ) ∧
    ∀ s t : ℝ, s ≤ t → ∀ A : Set (Iic s → Bool), MeasurableSet A →
      let B := {ω | (fun u : Iic s ↦ Y u ω) ∈ A}
      prob (B ∩ {ω | Y t ω}) = δ * prob B +
        Real.exp (-Λ * (t - s)) * (prob (B ∩ {ω | Y s ω}) - δ * prob B)

/-- A marked birth configuration on the real line, stored as a measure on time and marks
for each integer-indexed unit interval. Its full measure is the sum of the coordinates. -/
abbrev Births (α : Type*) [MeasurableSpace α] := ℤ → Measure (ℝ × α)

/-- Poisson arrivals on the entire time axis at nonnegative rate $r$, independently marked
with probability law $F$. In each strip $[n,n+1)$ take a Poisson point process with finite
intensity $r\,du\,F(dx)$, independently over all integers $n$. -/
def birthLaw {α : Type*} [MeasurableSpace α] (r : ℝ≥0) (F : Measure α)
    [IsProbabilityMeasure F] : ProbabilityMeasure (Births α) :=
  ⟨Measure.infinitePi fun n : ℤ ↦
    poissonPointProcess (r • ((volume.restrict (Ico (n : ℝ) (n + 1))).prod F)), inferInstance⟩

/-- A potential mRNA birth carries its nonnegative lifetime and an entire configuration of
potential protein births, each marked with the protein's nonnegative lifetime. -/
abbrev Transcriptions := Births (ℝ≥0 × Births ℝ≥0)

/-- Product law of the gene outcome and potential mRNA births at rate $r_2$. Independently
for each mRNA, the lifetime has law $F_2$ and the translation process has rate $r_3$ and
protein lifetime law $F_3$, independently of the mRNA lifetime. Both rates are nonnegative.

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, §2, Propositions 1 and 3 and Theorem 1)
(not read; unverified)][fromion2012stochastic]. -/
def expressionLaw (μ : ProbabilityMeasure Ω) (r₂ r₃ : ℝ≥0) (F₂ F₃ : Measure ℝ≥0)
    [IsProbabilityMeasure F₂] [IsProbabilityMeasure F₃] : Measure (Ω × Transcriptions) :=
  let marks := F₂.prod (birthLaw r₃ F₃).toMeasure
  μ.toMeasure.prod (birthLaw r₂ marks).toMeasure

/-- Number of mRNAs present at time zero, counting a potential birth at $u$ of lifetime $v$
exactly when the gene is active at $u$ and $u\le 0\le u+v$. Counts may be infinite.

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, Proposition 1 and Theorem 1)
(not read; unverified)][fromion2012stochastic]. -/
def mrnaCount (Y : ℝ → Ω → Bool) (ω : Ω × Transcriptions) : ℝ≥0∞ :=
  Measure.sum ω.2 {x | x.1 ≤ 0 ∧ 0 ≤ x.1 + x.2.1 ∧ Y x.1 ω.1}

/-- For an mRNA born at $u$ with lifetime $v$, count the potential translations from its
configuration $N$ occurring in $[u,u+v]$ whose protein survives to zero. Both endpoints
of the protein lifetime interval are included as well. -/
def proteinsFrom (u : ℝ) (v : ℝ≥0) (N : Births ℝ≥0) : ℝ≥0∞ :=
  Measure.sum N {p | p.1 ∈ Icc u (u + v) ∧ p.1 ≤ 0 ∧ 0 ≤ p.1 + p.2}

/-- Number of proteins present at time zero, possibly infinite. For each mRNA born at $u$
with the gene active, count translations in its lifetime interval $[u,u+v]$ whose protein
lifetime interval contains zero. The mRNA itself need not survive until zero.

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, §2 and Proposition 3)
(not read; unverified)][fromion2012stochastic]. -/
def proteinCount (Y : ℝ → Ω → Bool) (ω : Ω × Transcriptions) : ℝ≥0∞ :=
  ∫⁻ x, if Y x.1 ω.1 then proteinsFrom x.1 x.2.1 x.2.2 else 0 ∂Measure.sum ω.2

/-- For a nonnegative lifetime of law $F$ with finite positive mean, the strict survival
probability at $x$ divided by the mean. In particular an atom at $x$ is excluded.
The formula gives zero when the mean integral is zero or undefined.

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, §2, model) (not read; unverified)][fromion2012stochastic]. -/
def normalizedTail (F : Measure ℝ≥0) (x : ℝ) : ℝ :=
  F.real {v | x < (v : ℝ)} / (∫ v, (v : ℝ) ∂F)

end ThreeStageGeneExpression
