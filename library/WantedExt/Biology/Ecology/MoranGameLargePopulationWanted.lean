/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MoranGameGraphShapes
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Large-population asymptotics of fixation probabilities in the two-strategy Moran game

The two-strategy Moran game of `Domains.Biology.Ecology.MoranGameGraphShapes`, with positive
pay-offs `a, b, c, d`, a fixed intensity of selection `w ∈ [0, 1]` and population size `N`, has
fitnesses `fitA` and `fitB`, relative fitness `r i = ratio N a b c d w i` and fixation probability
`π i = fixation N a b c d w i` from `i` individuals of type `A`. The limit relative fitness at the
fraction `x` of type `A` is
`R x = (1 - w + w (a x + b (1 - x))) / (1 - w + w (c x + d (1 - x)))` (the convergence of `r i`
to it is not stated here), and the fitness potential is `L x = -∫₀ˣ log R`. The target statement
here gives the limits of `π` along the fractions `x = j / N₀ ∈ (0, 1)` with `N` a multiple of
`N₀`, in each evolutionary scenario read off the signs of `R 0 - 1` and `R 1 - 1`, and in the
coordination scenario the orders of `ρ_A = π 1` and `ρ_B = 1 - π (N - 1)`. It remains wanted.

## References

* E. P. Souza, E. M. Ferreira and A. G. M. Neves, *Fixation probabilities for the Moran process
  in evolutionary games with two strategies: graph shapes and large population asymptotics*,
  arXiv:1805.00117 (2018), Hypothesis 1 (Section 2), Section 4 and Sections 5 and 6; published
  as J. Math. Biol. 78 (2019), 1033–1065.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace WantedExt.Biology.Ecology.MoranGameLargePopulationWanted

open Domains.Biology.Ecology.MoranGameGraphShapes (fixation ratio)

/-- **Large-population asymptotics of the fixation probabilities of the two-strategy Moran
game.** Let $a, b, c, d > 0$ and $0 \le w \le 1$. For $N$ individuals, write $r_i$ for the relative
fitness of $A$ with $i$ individuals of type $A$ (`ratio`), $\pi_i$ for the fixation probability of
$A$ from $i$ individuals (`fixation`), $\rho_A(N) = \pi_1$ and $\rho_B(N) = 1 - \pi_{N-1}$. Let
$$R(x) = \frac{1 - w + w(a x + b(1-x))}{1 - w + w(c x + d(1-x))}, \qquad
L(x) = -\int_0^x \log R(t)\, dt.$$
For $x = j / N_0$ with natural numbers $0 < j < N_0$, write $\Pi_N(x) = \pi_{N x}$ along the
multiples $N = N_0 m$, so that $N x = j m$. Then:

1. *(Reading the invasion scenario.)* If $R(0) > 1$ (resp. $R(0) < 1$), then $r_1 > 1$
   (resp. $r_1 < 1$) for all large $N$; if $R(1) > 1$ (resp. $R(1) < 1$), then $r_{N-1} > 1$
   (resp. $r_{N-1} < 1$) for all large $N$.
2. *(Dominance.)* If $R(0) > 1$ and $R(1) > 1$, then $\Pi_N(x) \to 1$ as $m \to \infty$; if
   $R(0) < 1$ and $R(1) < 1$, then $\Pi_N(x) \to 0$.
3. *(Coexistence, $R(0) > 1 > R(1)$.)* $\Pi_N(x) \to 0$ if $L(1) > 0$ and $\Pi_N(x) \to 1$ if
   $L(1) < 0$. For all large $N$, $r_1 > 1 > r_{N-1}$, with $\rho_A < 1/N < \rho_B$ if $L(1) > 0$
   and $\rho_B < 1/N < \rho_A$ if $L(1) < 0$; so if $L(1) \ne 0$, then $\rho_A > 1/N$ and
   $\rho_B > 1/N$ do not both hold for large $N$.
4. *(Coordination, $R(0) < 1 < R(1)$.)* There is exactly one $x^* \in (0,1)$ with $R(x^*) = 1$;
   it is the unique maximizer of $L$ on $[0, 1]$. For $x < x^*$, $\Pi_N(x) \to 0$, and for
   $x > x^*$, $\Pi_N(x) \to 1$. As $N \to \infty$,
   $\rho_A = \Theta\big(N^{-1/2} e^{-N L(x^*)}\big)$ and
   $\rho_B = \Theta\big(N^{-1/2} e^{-N (L(x^*) - L(1))}\big)$; $N \rho_A \to 0$ and
   $N \rho_B \to 0$; and for all large $N$, $r_1 < 1 < r_{N-1}$, $\rho_A < 1/N$ and
   $\rho_B < 1/N$.

The conditions $R(0) \ne 1$ or $R(1) \ne 1$ force $w > 0$.

Source: E. P. Souza, E. M. Ferreira and A. G. M. Neves, *Fixation probabilities for the Moran
process in evolutionary games with two strategies: graph shapes and large population
asymptotics*, arXiv:1805.00117 (2018), Hypothesis 1 (Section 2), Section 4 (the definitions of
$R$ and $L$), Section 5 (Proposition 5, Theorems 2–4, Corollary 1) and Section 6 (Theorems 5
and 6). -/
theorem_wanted fixation_largePopulation_asymptotics {a b c d w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let R : ℝ → ℝ := fun x =>
      (1 - w + w * (a * x + b * (1 - x))) / (1 - w + w * (c * x + d * (1 - x)))
    let L : ℝ → ℝ := fun x => -(∫ t in (0 : ℝ)..x, Real.log (R t))
    let ρA : ℕ → ℝ := fun N => fixation N a b c d w 1
    let ρB : ℕ → ℝ := fun N => 1 - fixation N a b c d w (N - 1)
    -- 1. the invasion scenario for large `N` is read off the signs of `R 0 - 1` and `R 1 - 1`
    (1 < R 0 → ∀ᶠ N : ℕ in atTop, 1 < ratio N a b c d w 1) ∧
    (R 0 < 1 → ∀ᶠ N : ℕ in atTop, ratio N a b c d w 1 < 1) ∧
    (1 < R 1 → ∀ᶠ N : ℕ in atTop, 1 < ratio N a b c d w (N - 1)) ∧
    (R 1 < 1 → ∀ᶠ N : ℕ in atTop, ratio N a b c d w (N - 1) < 1) ∧
    -- 2. dominance
    (1 < R 0 → 1 < R 1 → ∀ N₀ j : ℕ, 0 < j → j < N₀ →
      Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 1)) ∧
    (R 0 < 1 → R 1 < 1 → ∀ N₀ j : ℕ, 0 < j → j < N₀ →
      Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 0)) ∧
    -- 3. coexistence
    (1 < R 0 → R 1 < 1 →
      (0 < L 1 → ∀ N₀ j : ℕ, 0 < j → j < N₀ →
        Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 0)) ∧
      (L 1 < 0 → ∀ N₀ j : ℕ, 0 < j → j < N₀ →
        Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 1)) ∧
      (0 < L 1 → ∀ᶠ N : ℕ in atTop,
        1 < ratio N a b c d w 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          ρA N < 1 / (N : ℝ) ∧ 1 / (N : ℝ) < ρB N) ∧
      (L 1 < 0 → ∀ᶠ N : ℕ in atTop,
        1 < ratio N a b c d w 1 ∧ ratio N a b c d w (N - 1) < 1 ∧
          1 / (N : ℝ) < ρA N ∧ ρB N < 1 / (N : ℝ)) ∧
      (L 1 ≠ 0 → ∀ᶠ N : ℕ in atTop, ¬(1 / (N : ℝ) < ρA N ∧ 1 / (N : ℝ) < ρB N))) ∧
    -- 4. coordination
    (R 0 < 1 → 1 < R 1 →
      (∃! xstar : ℝ, xstar ∈ Set.Ioo (0 : ℝ) 1 ∧ R xstar = 1) ∧
      ∀ xstar ∈ Set.Ioo (0 : ℝ) 1, R xstar = 1 →
        (∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ xstar → L y < L xstar) ∧
        (∀ N₀ j : ℕ, 0 < j → j < N₀ → (j : ℝ) / N₀ < xstar →
          Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 0)) ∧
        (∀ N₀ j : ℕ, 0 < j → j < N₀ → xstar < (j : ℝ) / N₀ →
          Tendsto (fun m : ℕ => fixation (N₀ * m) a b c d w (j * m)) atTop (𝓝 1)) ∧
        ρA =Θ[atTop] (fun N : ℕ => (Real.sqrt N)⁻¹ * Real.exp (-((N : ℝ) * L xstar))) ∧
        ρB =Θ[atTop]
          (fun N : ℕ => (Real.sqrt N)⁻¹ * Real.exp (-((N : ℝ) * (L xstar - L 1)))) ∧
        Tendsto (fun N : ℕ => (N : ℝ) * ρA N) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => (N : ℝ) * ρB N) atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          ratio N a b c d w 1 < 1 ∧ 1 < ratio N a b c d w (N - 1) ∧
            ρA N < 1 / (N : ℝ) ∧ ρB N < 1 / (N : ℝ))

end WantedExt.Biology.Ecology.MoranGameLargePopulationWanted
