/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import MathlibExt.Geometry.Manifold.SmoothBoundary
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

@[expose] public section

namespace WantedExt.Analysis.GradientDivergenceEnergyWanted

open MeasureTheory
open scoped ContDiff Manifold
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open MetaMathlibExt (jacobianMatrix)
open MathlibExt.Probability.FokkerPlanck (divergence)

/-- **Gradient and divergence energy of a vector field.** Let $n \ge 1$, let
$\Omega \subset \mathbb{R}^n$ be a smooth bounded domain, let $\alpha,\beta \in \mathbb{R}$,
and let $u : \overline{\Omega} \to \mathbb{R}^n$ be smooth. The energy functional is
$$\Phi[v] = \frac12 \int_\Omega \left(
  \alpha \sum_{j,k=1}^n (\partial_j v_k)^2
  + \beta \left(\sum_{j=1}^n \partial_j v_j\right)^2\right)\,dx$$
for every smooth vector field $v$. The accompanying stationarity predicate holds exactly
when, for every admissible smooth direction $\eta$, the first variation exists and satisfies
$$\left.\frac{d}{ds}\right|_{s=0}\Phi[u+s\eta] = 0.$$

Here a domain is nonempty, connected and open, and smoothness means $C^\infty$ on
$\overline{\Omega}$. Fields are represented by ambient functions restricted to this closure.
Admissibility is a supplied predicate specifying the permitted directions.
Integration uses Lebesgue measure and the Euclidean norm on $\mathbb{R}^n$.
The returned pair consists of $\Phi$ and the stationarity proposition for $u$.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2,
Example 10.4.2(a), (10.4.12), p. 312; §10.3.1–2, Definitions 10.3.1–2 and
smoothness convention, p. 307,
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322. -/
def_wanted gradientDivergenceEnergy (n : ℕ) (_hn : 0 < n)
    (Ω : Set (Rn n)) (_hΩconnected : IsConnected Ω)
    (_hΩsmooth : Manifold.HasSmoothBoundary 𝓘(ℝ, Rn n) Ω)
    (_hΩbounded : Bornology.IsBounded Ω) (α β : ℝ)
    (u : Rn n → Rn n) (_hu : ContDiffOn ℝ ∞ u (closure Ω))
    (admissible : (Rn n → Rn n) → Prop) :
    { p : ((Rn n → Rn n) → ℝ) × Prop //
      (∀ v : Rn n → Rn n, ContDiffOn ℝ ∞ v (closure Ω) →
        p.1 v = (1 / 2 : ℝ) * ∫ x in Ω,
          (α * ∑ j : Fin n, ∑ k : Fin n,
            (jacobianMatrix (fun y => WithLp.ofLp (v (WithLp.toLp 2 y)))
              (WithLp.ofLp x) k j) ^ 2) +
          β * (divergence (fun y => WithLp.ofLp (v (WithLp.toLp 2 y)))
            (WithLp.ofLp x)) ^ 2) ∧
      (p.2 ↔ ∀ η : Rn n → Rn n, admissible η →
        ContDiffOn ℝ ∞ η (closure Ω) →
        HasDerivAt (fun s : ℝ => p.1 (fun x => u x + s • η x)) 0 0) }

end WantedExt.Analysis.GradientDivergenceEnergyWanted
