/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.InformationTheory.TransferEntropyDelay

/-! # Deterministic perturbations of a bivariate Gaussian autoregression -/

@[expose] public section

namespace WantedExt.Biology.DynamicCausalStrengthWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open WantedExt.Biology.TransferEntropyDelayWanted

abbrev Path := ℤ → ℝ × ℝ
abbrev History (p : ℕ) := (Fin p → ℝ) × (Fin p → ℝ)

def target (t : ℤ) (ω : Path) := (ω t).1
def cause (t : ℤ) (ω : Path) := (ω t).2

def history (p : ℕ) (t : ℤ) (ω : Path) : History p :=
  (delayState target p (t - 1) ω, delayState cause p (t - 1) ω)

-- Parameters held fixed when changing the two innovation means.
structure SVAR (p : ℕ) where
  start : ℤ
  initial : Measure (History p)
  gaussian : IsGaussian initial
  a : ℤ → Fin p → ℝ
  b : ℤ → Fin p → ℝ
  c : ℤ → Fin p → ℝ
  d : ℤ → Fin p → ℝ
  v₁ : ℤ → ℝ≥0
  v₂ : ℤ → ℝ≥0

variable {p : ℕ}

noncomputable def SVAR.predict (M : SVAR p) (t : ℤ) (h : History p) : ℝ × ℝ :=
  (dotProduct (M.a t) h.1 + dotProduct (M.b t) h.2,
   dotProduct (M.c t) h.1 + dotProduct (M.d t) h.2)

-- Only the observation window and its initial lags enter the law of a trial.
def SVAR.IsTrial (M : SVAR p) (k : Path) (μ : ProbabilityMeasure Path) (t : ℤ) : Prop :=
  HasLaw (history p M.start) M.initial μ.toMeasure ∧
  ∀ u ∈ Set.Icc M.start t,
    let η := fun ω : Path ↦ ω u - M.predict u (history p u ω)
    0 < M.v₁ u ∧ 0 < M.v₂ u ∧
    HasLaw η ((gaussianReal (k u).1 (M.v₁ u)).prod (gaussianReal (k u).2 (M.v₂ u))) μ.toMeasure ∧
    IndepFun η (fun ω : Path ↦ fun s : Set.Ico (M.start - p) u ↦ ω s) μ.toMeasure

-- The structural law is specified even at lag pairs off the observational support.
noncomputable def SVAR.mechanism (M : SVAR p) (k : Path) (t : ℤ) (h : History p) : Measure ℝ :=
  gaussianReal ((M.predict t h).1 + (k t).1) (M.v₁ t)

-- Mix only the source input, using its unconditional history law at r.
-- Taking r = t gives DCS; a baseline r gives relative DCS.
noncomputable def SVAR.strength (M : SVAR p) (k : Path) (μ : ProbabilityMeasure Path)
    (t r : ℤ) : ℝ≥0∞ :=
  let ρ := μ.toMeasure.map (delayState cause p (r - 1))
  ∫⁻ ω, InformationTheory.klDiv (M.mechanism k t (history p t ω))
    (ρ.bind fun y ↦ M.mechanism k t (delayState target p (t - 1) ω, y)) ∂μ.toMeasure

/-- **Innovation means and directed influence.** Consider a bivariate linear SVAR of order
$p\ge 0$ on any integer interval $[s,t]$, with a fixed jointly Gaussian initial law for the two
$p$-lag vectors at $s$ (possibly singular). At each time $u$ the two signals equal a deterministic
linear function of the two lag vectors, newest first, plus a pair of independent Gaussian
innovations independent of the past. Coefficients, means and strictly positive variances may all
vary with $u$. Each law describes one of the i.i.d. trials.

Measure transfer entropy from signal 2 to signal 1 in nats by the conditional mutual information
of the current target and the source history given the target history (both of length $p$ at
lag one). Causal strength is the expected KL divergence from the structural target law given both
histories to its mixture with the source history replaced by an independent draw at time $r$.
Use the structural Gaussian law even off support. For DCS take $r=t$; for relative DCS take a
baseline $s\le r<t$. Both information measures use extended nonnegative values.

Shao, Logothetis and Besserve state that changing the two innovation mean sequences arbitrarily,
with everything else fixed, preserves transfer entropy and DCS at $t$. Relative DCS can differ
for some such change after the baseline.

Source: [K. Shao, N. K. Logothetis and M. Besserve, *Information theoretic measures of causal
influences during transient neural events* (Eqs. (2a)–(2b), §§2.2–2.4,
Proposition 1)][shao2023causal] (not read; unverified) -/
theorem_wanted innovationMean_invariance :
    (∀ (p : ℕ) (M : SVAR p) (k k' : Path) (μ ν : ProbabilityMeasure Path) (t : ℤ),
      M.start ≤ t → M.IsTrial k μ t → M.IsTrial k' ν t →
        transferEntropySPO μ cause target p p t 1 = transferEntropySPO ν cause target p p t 1 ∧
        M.strength k μ t t = M.strength k' ν t t) ∧
    (∃ (p : ℕ) (M : SVAR p) (k k' : Path) (μ ν : ProbabilityMeasure Path) (t r : ℤ),
      M.start ≤ r ∧ r < t ∧ M.IsTrial k μ t ∧ M.IsTrial k' ν t ∧
        (∀ u ∈ Set.Icc M.start r, k u = k' u) ∧ (∃ u ∈ Set.Ioc r t, k u ≠ k' u) ∧
        M.strength k μ t r ≠ M.strength k' ν t r)

end WantedExt.Biology.DynamicCausalStrengthWanted
