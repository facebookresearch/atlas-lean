/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisherGenerator

@[expose] public section

set_option autoImplicit false

open Convexity ProbabilityTheory
open WantedExt.Biology.WrightFisherGeneratorWanted
open scoped BigOperators

namespace WantedExt.Biology.WrightFisherParentIndependentMutationWanted

/-- **The $K$-allele generator with parent-independent mutation.**
Let $K \ge 2$ and let $\nu$ be a probability vector on the $K$ alleles. Parent-independent
mutation at total rate $\theta/2$ gives a rate matrix $Q$ with
$q_{ij} = \frac{\theta}{2}\nu_j$ for $i \ne j$ and
$q_{ii} = -\frac{\theta}{2}(1-\nu_i)$. The assumption $\theta \ge 0$ ensures that the
off-diagonal rates are nonnegative. At every $x \in \Delta_{K-1}$, the mutation drift in
coordinate $i$ is $\sum_j x_j q_{ji} = \frac{\theta}{2}(\nu_i-x_i)$.

Without selection, for every twice continuously differentiable function
$f : \mathbb R^K \to \mathbb R$ and its restriction $g$ to $\Delta_{K-1}$, the generator satisfies
$Lg(x) = \frac12\sum_{i,j} x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)
+ \frac{\theta}{2}\sum_i(\nu_i-x_i)\,\partial_i f(x)$ at every $x \in \Delta_{K-1}$.

Sources: R. C. Griffiths and D. Spanò, “Diffusion processes and coalescent trees” (2010),
§2, (2.12); A. D. Barbour, S. N. Ethier and R. C. Griffiths, “A transition function expansion
for a diffusion model with selection” (2000), §1, (1.2)–(1.3); R. Durrett,
*Probability Models for DNA Sequence Evolution*, 2nd ed. (2008), §8.1.2. -/
theorem_wanted wrightFisherGenerator_parentIndependentMutation
    (K : ℕ) (hK : 2 ≤ K) (θ : ℝ) (_hθ : 0 ≤ θ) (ν : StdSimplex ℝ (Fin K)) :
    let Q : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j =>
      if i = j then -(θ / 2) * (1 - ν.weights i) else (θ / 2) * ν.weights j
    ∃ hQ : IsRateMatrix Q,
      (∀ (x : StdSimplex ℝ (Fin K)) (i : Fin K),
        (∑ j, x.weights j * Q j i) = (θ / 2) * (ν.weights i - x.weights i)) ∧
      ∀ (f : (Fin K → ℝ) → ℝ) (g : C2SimplexFunction K),
        ContDiff ℝ 2 f → (g.val = fun y => f y.weights) →
        ∀ x : StdSimplex ℝ (Fin K),
          (wrightFisherGenerator K hK Q hQ 0).val g x =
            (1 / 2 : ℝ) *
              (∑ i, ∑ j, x.weights i * ((if i = j then 1 else 0) - x.weights j) *
                fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x.weights (Pi.single i 1)) +
            (θ / 2) * (∑ i, (ν.weights i - x.weights i) * fderiv ℝ f x.weights (Pi.single i 1))

end WantedExt.Biology.WrightFisherParentIndependentMutationWanted

end
