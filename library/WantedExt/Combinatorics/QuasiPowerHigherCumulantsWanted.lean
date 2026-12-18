/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted

/--
**Higher cumulants under a quasi-power approximation.** Let $X_n$ be real random variables on a
probability space whose moment generating functions $M_n(t) = \mathbb{E}[\exp(tX_n)]$ are finite
for $-R < t < R$ with $R > 0$, and write $M_n(s)$ for their holomorphic extensions to the disc
$|s| < R$. Let $U, V$ be holomorphic on a neighbourhood of $|s| \le R$, and let $b_n, h_n$ be
positive reals tending to infinity. Suppose $M_n(s) = \exp(b_n U(s) + V(s))(1 + O(h_n^{-1}))$
uniformly for $|s| < R$. For fixed $j \ge 3$, the $j$th cumulant
$c_{n,j}$, the $j$th derivative at zero of $s \mapsto \mathrm{Log}\, M_n(s)$ with the principal
logarithm, satisfies $c_{n,j} = b_n U^{(j)}(0) + V^{(j)}(0) + O_j(h_n^{-1})$ as $n \to \infty$,
with the $O_j$ constant allowed to depend on $j$.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §IX.5, Lemma IX.1, (31) and the fixed-order differentiation of the
logarithm in the first paragraph of its proof, p. 646; Note IX.21, p. 647
(https://ac.cs.princeton.edu/home/AC.pdf). For the transform and cumulant-generating function
conventions, see §IX.4.2, p. 639, and Appendix C.3, Note C.4, p. 774.
-/
public theorem_wanted higher_cumulants_of_quasi_power
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 < R)
    (X : ℕ → Ω → ℝ)
    (hXmeas : ∀ n, Measurable (X n))
    (hXint : ∀ n, ∀ t ∈ Set.Ioo (-R) R,
      MeasureTheory.Integrable (fun ω => Real.exp (t * X n ω)) μ)
    (U V : ℂ → ℂ)
    (hUV : ∃ R' : ℝ, R < R' ∧
      DifferentiableOn ℂ U (Metric.ball (0 : ℂ) R') ∧
      DifferentiableOn ℂ V (Metric.ball (0 : ℂ) R'))
    (b h : ℕ → ℝ)
    (hbpos : ∀ n, 0 < b n) (hhpos : ∀ n, 0 < h n)
    (hbtop : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hhtop : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hquasi : ∃ C : ℝ, Filter.Eventually
      (fun n => ∀ s ∈ Metric.ball (0 : ℂ) R,
        ‖ProbabilityTheory.complexMGF (X n) μ s /
          Complex.exp (((b n : ℂ) * U s + V s)) - 1‖ ≤ C * (h n)⁻¹)
      Filter.atTop)
    (j : ℕ) (hj : 3 ≤ j) :
    Asymptotics.IsBigO Filter.atTop
      (fun n => iteratedDeriv j
        (fun s => Complex.log (ProbabilityTheory.complexMGF (X n) μ s)) (0 : ℂ) -
        ((b n : ℂ) * iteratedDeriv j U (0 : ℂ) + iteratedDeriv j V (0 : ℂ)))
      (fun n => (h n)⁻¹)

end MathlibExt.Combinatorics.QuasiPowerHigherCumulantsWanted
