/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.LinearPMap
public import MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure.Integral

/-!
# Spectral integration of real measurable functions

The real spectral integral is a partial linear operator. Its values are norm limits of
`ProjectionValuedMeasure.spectralIntegral` applied to bounded truncations.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
open MathlibExt.MeasureTheory.Function

namespace MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure

variable {X : Type*} {H : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral integration against a projection-valued measure.** Let $P$ be a projection-valued
measure on a measurable space $X$ acting on a complex Hilbert space $H$, not necessarily
separable. Use the inner product linear in the second variable. The coefficient measure
$\mu_{x,y}(S)=\langle x,P(S)y\rangle$ is `P.scalarMeasure y x`. For bounded measurable
$f:X\to\mathbb C$, the bounded integral $f(P)$ used below is characterized by
$\langle x,f(P)y\rangle=\int_X f\,d\mu_{x,y}$ for all $x,y\in H$ (`inner_spectralIntegral_apply`).

For any measurable $g:X\to\mathbb R$, not necessarily bounded, construct the partial
complex-linear operator $g(P)$ with domain exactly the vectors $y$ for which
$\int_X |g|^2\,d\mu_{y,y}<\infty$. The positive diagonal measure is represented by its
variation, which assigns $\|P(S)y\|^2$ to each measurable $S$. For each such $y$, the vectors
$g_n(P)y$ converge in norm to $g(P)y$, where $g_n=g\,1_{\{|g|\le n\}}$.

Source: [C. Remling, *Functional Analysis 2* (Ch. 11, pp. 135–137, Lemma 11.17 and
Theorem 11.18(a,b), including the proof)][remling2021unbounded]. Remling uses $|g|<n$;
the `SpectralTruncation` test checks that including the endpoints preserves the norm limit.
For the inclusive cutoff on the real line see [G. Teschl, *Mathematical Methods in Quantum
Mechanics* (§3.1, (3.26)–(3.28), p. 103)][teschl2014mathematical]. -/
public def_wanted realSpectralIntegral (P : ProjectionValuedMeasure X H) (g : X → ℝ)
    (hg : Measurable g) :
    let cut (n : ℕ) := BoundedMeasurableFunction.ofBound
      (fun t ↦ if |g t| ≤ n then (g t : ℂ) else 0)
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const)
        (Complex.measurable_ofReal.comp hg) measurable_const) n (by
          intro t
          split
          · simpa only [Complex.norm_real, Real.norm_eq_abs] using ‹|g t| ≤ (n : ℝ)›
          · simp)
    { T : H →ₗ.[ℂ] H //
      (∀ y : H, y ∈ T.domain ↔ (∫⁻ t, ‖g t‖ₑ ^ 2 ∂(P.scalarMeasure y y).variation) < ∞) ∧
      ∀ y : T.domain, Tendsto (fun n ↦ P.spectralIntegral (cut n) y.val) atTop (𝓝 (T y)) }

end MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure
