/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

open MeasureTheory Filter Topology

namespace WantedExt.MeasureTheory.VagueConvergenceWanted

/-- **Vague convergence on compactly supported tests.** $P(\mu_j, \mu)$ holds for a sequence
$\mu_1,\mu_2,\ldots$ and a limit $\mu$ of Borel measures on $\mathbb R^n$ if and only if each
$\mu_j$ and $\mu$ are positive Radon measures and $\lim_{j\to\infty}\int_{\mathbb R^n}
f\,d\mu_j=\int_{\mathbb R^n} f\,d\mu$ for every $f$ in $C_c(\mathbb R^n)$, i.e. every real
continuous $f$ for which the closure of $\{x:f(x)\ne0\}$ is compact. Integrals are with respect to
the Borel measures they induce. Source: Juha Kinnunen, *Real Analysis* (Aalto University, 2026),
§5.3, Definition
5.12, p. 131; §1.6, Definition 1.54, p. 26 for compact support; §4.1, Definition 4.1(3), p. 86 for
the Radon convention. -/
def_wanted VagueConvergence (n : ℕ) :
  { P : ((ℕ → Measure (Fin n → ℝ)) → Measure (Fin n → ℝ) → Prop) //
    ∀ μs μ, P μs μ ↔
      (∀ j, (μs j).Regular) ∧ μ.Regular ∧
      ∀ f : (Fin n → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ x, f x ∂(μs j)) atTop (𝓝 (∫ x, f x ∂μ)) }

end WantedExt.MeasureTheory.VagueConvergenceWanted
