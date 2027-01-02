/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Trade.MelitzIndustryEquilibrium

/-!
# Unique survival cutoff in the Melitz model

In the Melitz model, the repository page states that the zero-profit and free-entry conditions
pin down the survival cutoff as the unique root of an equation that involves neither the sector's
expenditure nor its input supply (`exists_unique_survivalCutoff`).

## References

* [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade*][melitz2014heterogeneous]
  (not read; unverified)
-/

public section

namespace WantedExt.Economics

open MeasureTheory Filter Topology WantedExt.Economics.MelitzIndustryEquilibriumWanted
open scoped ENNReal

/-- **Unique survival cutoff in the Melitz model.** In the industry equilibrium with heterogeneous
firms, define

$$J(\varphi^*) = \int_{\varphi^*}^\infty \Bigl[\Bigl(\frac{\varphi}{\varphi^*}\Bigr)^{\sigma - 1}
- 1\Bigr] dG(\varphi) \qquad (\varphi^* > 0).$$

The repository page states that the zero-profit and free-entry conditions hold if and only if

$$f J(\varphi^*) = f_E \qquad\text{and}\qquad B/w = f (\varphi^*)^{1-\sigma},$$

that $J$ is decreasing, strictly so where $G(\varphi^*) < 1$, with $J(\varphi^*) \to \infty$ as
$\varphi^* \to 0$ and $J(\varphi^*) \to 0$ as $\varphi^* \to \infty$, and hence that there is a
unique equilibrium cutoff $\varphi^*$ and a unique market demand $B/w$, neither depending on the
sector's expenditure $X$ or input supply $L$.

Here the model's data and hypotheses are those of `melitzIndustryEquilibrium`: the productivity
law $G$ has the density `g`, zero on $(-\infty, 0]$, and a finite $(\sigma - 1)$-moment. $B$ is the
profit shifter and $\pi(\varphi) = B \varphi^{\sigma - 1} - wf$ the profit from producing, and the
zero-profit and free-entry conditions are $B (\varphi^*)^{\sigma - 1} = wf$ and
$\int_{[\varphi^*, \infty)} \pi \, dG = w f_E$. "Decreasing" is read on $(0, \infty)$, and "strictly
so where $G(\varphi^*) < 1$" as $J(c_2) < J(c_1)$ for $0 < c_1 < c_2$ with $G((-\infty, c_1]) < 1$.
The Lean statement reads the page's unique equilibrium cutoff as a positive root $c$ of
$f J = f_E$, unique among positive numbers, that is the cutoff of every equilibrium of the model,
with $B/w = f c^{1 - \sigma}$, and its independence of $X$ and $L$ as the absence of $X$ and $L$
from the equation $f J = f_E$.

Main's `Domains.Economics.Trade.BRSCutoff` studies the same function: $f J(c)$ is
`entryValue G f 1 σ c`, the integrals over $[c, \infty)$ and $(c, \infty)$ agreeing because $G$
has a density. There `entryValue_lt` gives the strict decrease where it is positive,
`cutoff_unique` the uniqueness of a positive root, and
`WantedExt.Economics.BRSCutoffWanted.exists_cutoff` states the existence of one.

Source: as stated on the repository page `unique-survival-cutoff.md` in the folder
`heterogeneous-firms-and-selection/` of `graph/roadmap/Economics/international-economics/`, which
credits [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (Section 4.1, equation (5)
and the monotonicity and limit argument after it)][melitz2014heterogeneous] (not read;
unverified). -/
theorem_wanted exists_unique_survivalCutoff (σ w X P f fE : ℝ) (hσ : 1 < σ) (hw : 0 < w)
    (hX : 0 < X) (hP : 0 < P) (hf : 0 < f) (hfE : 0 < fE) (G : Measure ℝ)
    [IsProbabilityMeasure G] (g : ℝ → ℝ≥0∞) (hgMeas : AEMeasurable g volume)
    (hG : G = volume.withDensity g) (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hmoment : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G) :
    let B := melitzProfitShift σ w (cesDemandShift X P σ)
    let J : ℝ → ℝ := fun c => ∫ φ in Set.Ici c, ((φ / c) ^ (σ - 1) - 1) ∂G
    (∀ c, 0 < c →
      ((B * c ^ (σ - 1) = w * f ∧ ∫ φ in Set.Ici c, melitzProfit B w f σ φ ∂G = w * fE) ↔
        (f * J c = fE ∧ B / w = f * c ^ (1 - σ)))) ∧
    AntitoneOn J (Set.Ioi 0) ∧
    (∀ c₁ c₂, 0 < c₁ → c₁ < c₂ → G.real (Set.Iic c₁) < 1 → J c₂ < J c₁) ∧
    Tendsto J (𝓝[>] 0) atTop ∧ Tendsto J atTop (𝓝 0) ∧
    ∃ c, 0 < c ∧ f * J c = fE ∧ (∀ c', 0 < c' → f * J c' = fE → c' = c) ∧
      ∀ (φstar ME M L R Prof : ℝ) (hφ : 0 < φstar) (hME : 0 ≤ ME),
        (melitzIndustryEquilibrium σ w X P f fE hσ hw hX hP hf hfE G g hgMeas hG hg hmoment
          φstar ME M L R Prof hφ hME).1 → φstar = c ∧ B / w = f * c ^ (1 - σ)

end WantedExt.Economics
