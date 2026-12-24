/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Resources.CapitalResourceDirectedTechnicalChange

/-!
# Balanced growth requires purely resource-augmenting progress

The wanted statement that, in the capital–resource economy with directed technical change and an
elasticity of substitution below one, the augmented capital–resource ratio follows an explicit law
of motion in every competitive equilibrium, and that along a balanced growth equilibrium this
ratio and the interest rate are constant and technical progress is purely resource-augmenting.

## Conventions

* Time is nonnegative: every claim is made for `t ∈ Set.Ici 0`, and time derivatives are taken
  within `Set.Ici 0`, as in the model.
* A competitive equilibrium is a path satisfying the production-side predicate of
  `capitalResourceDirectedTechnicalChange γ β σ C` together with the remaining conditions `C`, and a
  balanced growth equilibrium is a path satisfying its second predicate.
-/

public section

namespace WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

/-- **Balanced growth requires purely resource-augmenting progress.** Consider the
capital–resource economy with directed technical change given by
`capitalResourceDirectedTechnicalChange γ β σ C`. Time is $t \ge 0$, every claim below is made for
each such $t$, and a dot is the time derivative within nonnegative time (one-sided at $t = 0$).
Final output is a CES aggregate of a capital-intensive and a resource-intensive good, with weight
$\gamma$ on the capital-intensive good and elasticity of substitution $\sigma$, and each of the two
goods aggregates a continuum of varieties with exponent $\beta$. Write $K$ for capital, $R$ for
resource extraction, $n$ and $m$ for the numbers of capital and resource varieties,
$N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$ for the capital and resource
augmentations, $x = NK/(MR)$ for the augmented capital–resource ratio,
$f(x) = (\gamma x^{(\sigma-1)/\sigma} + 1 - \gamma)^{\sigma/(\sigma-1)}$ for the intensive-output
function, $f_x$ for its derivative, and $r$ for the interest rate. The model's production-side
conditions include $0 < \gamma < 1$, $0 < \beta < 1$ and $0 < \sigma < 1$, so $\sigma$ is below
one; for parameters outside these ranges no path satisfies them, and the three claims below hold
vacuously. A competitive equilibrium is a path satisfying the production-side conditions together
with the remaining equilibrium conditions $C$. A balanced growth equilibrium is a competitive
equilibrium in which every aggregate level and every additional endogenous level grows at a
finite constant rate, and each variety's output, input and price does so on the times when the
variety is active. Di Maria and Valente (2008, Lemma 1 and Propositions 1 and 2; not read;
unverified) state that:

1. in every competitive equilibrium the augmented capital–resource ratio evolves by

    $$\dot x = \frac{\sigma f(x)}{f_x(x)}\Bigl(\beta N f_x(x) - \frac{\dot M}{M}\Bigr);$$

2. in a balanced growth equilibrium $x$ is constant;
3. in a balanced growth equilibrium technical progress is purely resource-augmenting:
   $\dot N/N = 0$ and $\dot M/M = r$, and the interest rate $r$ is constant.

Source: as stated on the repository page [Balanced growth requires purely resource-augmenting progress](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/environmental-and-resource-economics/growth-and-resources/resource-augmenting-technical-change/balanced-growth-requires-purely-resource-augmenting-progress.md),
which credits [C. Di Maria and S. Valente, *Hicks meets Hotelling: the direction of technical
change in capital–resource economies* (Lemma 1, equations (21)–(23); Proposition 1, equations
(24)–(26); Proposition 2, equations (27)–(28) and, in its proof, the constancy of the interest
rate, p. 702)][dimaria2008hicks] (not read; unverified). -/
public theorem_wanted balancedGrowth_requires_purelyResourceAugmenting
    (γ β σ : ℝ) (C : EconomyPath → Prop) :
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.1 p → C p →
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (augmentedRatio β p)
          (σ * intensiveOutput γ σ (augmentedRatio β p t) /
              deriv (intensiveOutput γ σ) (augmentedRatio β p t) *
            (β * augmentation β p.n t * deriv (intensiveOutput γ σ) (augmentedRatio β p t) -
              resourceProgress β p t))
          (Set.Ici 0) t) ∧
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.2 p →
      ∃ x₀ : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), augmentedRatio β p t = x₀) ∧
    (∀ p, (capitalResourceDirectedTechnicalChange γ β σ C).1.2 p →
      (∀ t ∈ Set.Ici (0 : ℝ), capitalProgress β p t = 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), resourceProgress β p t = p.r t) ∧
      ∃ r₀ : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), p.r t = r₀)

end WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted
