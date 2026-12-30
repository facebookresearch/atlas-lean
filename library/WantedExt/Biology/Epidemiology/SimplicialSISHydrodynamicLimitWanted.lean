/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Hydrodynamic limit of simplicial SIS contagion on complete simplicial complexes

On `N` nodes forming a complete simplicial complex of order `M`, each node is susceptible or
infected, infected nodes recover at rate `γ`, and a susceptible node in an `(i + 1)`-node simplex
whose other `i` nodes are all infected receives the infection pressure `sᵢ N⁻ⁱ`. By symmetry the
number of infected nodes is a birth-and-death chain whose law solves the forward Kolmogorov
equations (`IsInfectedLaw`), with birth rate `infectionRate` and death rate `γ k`. Under the
source's assumptions on the scaled mean (`meanInfected`) and on the fluctuations
(`meanAbsFluctuation`), the infected density converges in law to the solution of the mean-field
equation given by `limitField`, whose positive steady states are described for `M = 2` and, by way
of the discriminant curve (`discriminantPairRate`, `discriminantTriangleRate`), for `M = 3`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SimplicialSISHydrodynamicLimitWanted

open Filter
open scoped Topology

/-- **Infection rate of the simplicial SIS contagion.** On `N` nodes forming a complete simplicial
complex of order `M`, when `k` nodes are infected the number of infected nodes increases by one at
rate `(N - k) ∑_{i=1}^{M} C(k, i) sᵢ / Nⁱ`: each of the `N - k` susceptible nodes lies in `C(k, i)`
simplices of `i + 1` nodes whose other `i` nodes are all infected, and each such simplex exerts the
pressure `rᵢ = sᵢ N⁻ⁱ`.

Source: introduced here, for the rates `a_k`, `β_k^△` and `δ_k^□` under the scalings
`r_i = s_i N^{-i}` of István Z. Kiss, Iacopo Iacopini, Péter L. Simon and Nicos Georgiou,
"Insights from exact social contagion dynamics on networks with higher-order structures",
*Journal of Complex Networks* 11 (2023), cnad044; numbering of arXiv:2309.12752, Equations
(II.20)–(II.22), (II.26) and (II.30). -/
noncomputable def infectionRate (N M : ℕ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((N : ℝ) - k) * ∑ i ∈ Finset.Icc 1 M, (Nat.choose k i : ℝ) * s i / (N : ℝ) ^ i

/-- **Law of the infected count of the simplicial SIS contagion.** `p t k` is the probability that
exactly `k` of the `N` nodes are infected at the time `t ≥ 0`: at every such time it is
nonnegative, sums to one over `k ≤ N`, vanishes for `k > N`, and solves the forward Kolmogorov
equations `ṗ_k = a_{k-1} p_{k-1} + γ (k + 1) p_{k+1} - (a_k + γ k) p_k`, where
`a_k = infectionRate N M s k` and the gain term is read as `0` when `k = 0`. The chain runs
forward from time `0`, so the derivative is taken within `[0, ∞)` and nothing is asked of `p` at a
negative time.

Source: introduced here, for the Kolmogorov equations of István Z. Kiss, Iacopo Iacopini,
Péter L. Simon and Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
higher-order structures", *Journal of Complex Networks* 11 (2023), cnad044; numbering of
arXiv:2309.12752, Equations (II.7) and (II.23), with the general pressures of (II.30). -/
def IsInfectedLaw (N M : ℕ) (s : ℕ → ℝ) (γ : ℝ) (p : ℝ → ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ k, 0 ≤ p t k) ∧
    (∀ t, 0 ≤ t → ∑ k ∈ Finset.range (N + 1), p t k = 1) ∧
    (∀ t, 0 ≤ t → ∀ k, N < k → p t k = 0) ∧
    ∀ t, 0 ≤ t → ∀ k, HasDerivWithinAt (fun t => p t k)
      ((if k = 0 then 0 else infectionRate N M s (k - 1) * p t (k - 1)) +
        γ * ((k : ℝ) + 1) * p t (k + 1) - (infectionRate N M s k + γ * (k : ℝ)) * p t k)
      (Set.Ici 0) t

/-- **Mean number of infected nodes.** `m^N(t) = E(I^N_t) = ∑_{k ≤ N} k p_k(t)`.

Source: introduced here, for `m^N(t)` of István Z. Kiss, Iacopo Iacopini, Péter L. Simon and
Nicos Georgiou, "Insights from exact social contagion dynamics on networks with higher-order
structures", *Journal of Complex Networks* 11 (2023), cnad044; numbering of arXiv:2309.12752,
Section II. -/
noncomputable def meanInfected (N : ℕ) (p : ℝ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (k : ℝ) * p t k

/-- **Mean absolute fluctuation of the infected density.** `E|η^N_t|` for the fluctuation
`η^N_t = (I^N_t - m^N(t)) / N` of the infected density about its mean, that is
`∑_{k ≤ N} p_k(t) |k / N - m^N(t) / N|`.

Source: introduced here, for `η^N_t` of István Z. Kiss, Iacopo Iacopini, Péter L. Simon and
Nicos Georgiou, "Insights from exact social contagion dynamics on networks with higher-order
structures", *Journal of Complex Networks* 11 (2023), cnad044; numbering of arXiv:2309.12752,
Equation (II.10). -/
noncomputable def meanAbsFluctuation (N : ℕ) (p : ℝ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), p t k * |(k : ℝ) / N - meanInfected N p t / N|

/-- **Mean-field vector field of the simplicial SIS contagion.** For a complete simplicial complex
of order `M` with pressures `s` and recovery rate `γ`,
`F(x) = (1 - x) ∑_{i=1}^{M} sᵢ xⁱ / i! - γ x`.

Source: introduced here, for the right-hand side of the limiting equation of István Z. Kiss,
Iacopo Iacopini, Péter L. Simon and Nicos Georgiou, "Insights from exact social contagion dynamics
on networks with higher-order structures", *Journal of Complex Networks* 11 (2023), cnad044;
numbering of arXiv:2309.12752, Equation (II.31). -/
noncomputable def limitField (M : ℕ) (s : ℕ → ℝ) (γ x : ℝ) : ℝ :=
  (1 - x) * ∑ i ∈ Finset.Icc 1 M, s i * x ^ i / (i.factorial : ℝ) - γ * x

/-- **Infection pressures of a complete simplicial 2-complex.** The pairwise rate `s₁ = λ`, the
triangle rate `s₂ = μ`, and `0` for every larger simplex.

Source: introduced here, for the scaled pressures of István Z. Kiss, Iacopo Iacopini,
Péter L. Simon and Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
higher-order structures", *Journal of Complex Networks* 11 (2023), cnad044; numbering of
arXiv:2309.12752, Equation (II.14). -/
def pressures₂ (lam mu : ℝ) : ℕ → ℝ := fun i => if i = 1 then lam else if i = 2 then mu else 0

/-- **Infection pressures of a complete simplicial 3-complex.** The pairwise rate `s₁ = λ`, the
triangle rate `s₂ = μ`, the tetrahedron rate `s₃ = θ`, and `0` for every larger simplex.

Source: introduced here, for the scaled pressures of István Z. Kiss, Iacopo Iacopini,
Péter L. Simon and Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
higher-order structures", *Journal of Complex Networks* 11 (2023), cnad044; numbering of
arXiv:2309.12752, Equation (II.26). -/
def pressures₃ (lam mu th : ℝ) : ℕ → ℝ :=
  fun i => if i = 1 then lam else if i = 2 then mu else if i = 3 then th else 0

/-- **Pairwise-rate coordinate of the discriminant curve of the simplicial 3-complex.** The
discriminant curve of the steady-state equation of a complete simplicial 3-complex with recovery
rate `γ` and tetrahedron rate `θ`, parametrised by the double root `x`, has pairwise-rate
coordinate `λ(x) = θ x² / 6 + γ (1 - 2x) / (1 - x)²`.

Source: introduced here, for the first component of the discriminant curve of István Z. Kiss,
Iacopo Iacopini, Péter L. Simon and Nicos Georgiou, "Insights from exact social contagion dynamics
on networks with higher-order structures", *Journal of Complex Networks* 11 (2023), cnad044;
numbering of arXiv:2309.12752, Equation (III.14). -/
noncomputable def discriminantPairRate (γ th x : ℝ) : ℝ :=
  th / 6 * x ^ 2 + γ * (1 - 2 * x) / (1 - x) ^ 2

/-- **Triangle-rate coordinate of the discriminant curve of the simplicial 3-complex.** The
discriminant curve of the steady-state equation of a complete simplicial 3-complex with recovery
rate `γ` and tetrahedron rate `θ`, parametrised by the double root `x`, has triangle-rate
coordinate `μ(x) = 2γ / (1 - x)² - 2θ x / 3`.

Source: derived here from the source's parametric representation, its Equations (III.10)–(III.13)
with (III.11), which give `μ = (f₀ f₁' - f₀' f₁) / (f₁ f₂' - f₁' f₂) = 2γ / (1 - x)² - 2θ x / 3`;
the source's Equation (III.14) prints `θ x / 3` for the last term, which does not solve its own
(III.10) and does not give its cusp condition (III.17), `θ (1 - x)³ = 6γ`, whereas the coordinate
above does. István Z. Kiss, Iacopo Iacopini, Péter L. Simon and Nicos Georgiou, "Insights from
exact social contagion dynamics on networks with higher-order structures", *Journal of Complex
Networks* 11 (2023), cnad044; numbering of arXiv:2309.12752. -/
noncomputable def discriminantTriangleRate (γ th x : ℝ) : ℝ :=
  2 * γ / (1 - x) ^ 2 - 2 * th / 3 * x

/-- **Hydrodynamic limit of simplicial SIS contagion on complete simplicial complexes.** Fix an
order `M ≥ 1`, nonnegative pressures `s`, a positive recovery rate `γ` and a time horizon `T > 0`,
and for every `N` let `p N` be the law of the infected count of the contagion on `N` nodes
(`IsInfectedLaw`). Assume that the scaled means `m^N(·) / N` converge uniformly on `[0, T]` to a
deterministic `m_I` and that the mean absolute fluctuations converge uniformly to `0` on `[0, T]`.
Then:

* for every `t ∈ [0, T]` the infected density `I^N_t / N` converges in law to `m_I t`, stated as
  the convergence of `∑_{k ≤ N} p_k^N(t) f(k / N)` to `f (m_I t)` for every bounded continuous
  `f : ℝ → ℝ`;
* `m_I` has, within `[0, T]`, the derivative `(1 - m_I t) ∑_{i=1}^{M} sᵢ (m_I t)ⁱ / i! - γ m_I t`
  (`limitField`);
* that vector field is `(s₁ - γ) x + ∑_{i=1}^{M-1} (s_{i+1} / (i+1)! - sᵢ / i!) x^{i+1} -
  s_M x^{M+1} / M!`;
* for `M = 2` with positive pairwise rate `λ` and triangle rate `μ`, the vector field is
  `(λ - γ) x + (μ/2 - λ) x² - (μ/2) x³ = x ((λ - γ) + (μ/2 - λ) x - (μ/2) x²)`; below the
  discriminant curve, `λ < -μ/2 + √(2μγ)`, it has no positive zero; above it with `λ > γ` it has
  exactly one; and above it with `λ < γ` and `μ > 2λ` it has exactly two, the larger with negative
  and the smaller with positive derivative, while the derivative at `0` is negative, so that the
  infection-free and the larger endemic steady state are both stable;
* for `M = 3` with positive `λ`, `μ` and tetrahedron rate `θ`, the vector field is
  `(λ - γ) x + (μ/2 - λ) x² + (θ/6 - μ/2) x³ - (θ/6) x⁴`; the branch `0 < x < 1` of the
  discriminant curve has a cusp point, a parameter at which both coordinates of the curve have
  vanishing derivative, when `θ > 6γ`, and is a convex arc, every point of the branch lying on
  one and the same side of the tangent line at every point of the branch, when `θ < 6γ`; and when
  `θ > 6γ` some nonempty open set of rates `(λ, μ)` in the positive quadrant gives three distinct
  positive steady states.

The clauses for `M = 2` and `M = 3` are statements about those orders and do not depend on the
order `M` of the hypotheses; they share only the recovery rate `γ`.
Stability is stated as the sign of the derivative of the scalar vector field at the steady state.
A cusp point is, as in the source, a parameter where both coordinate functions of the curve have
vanishing derivative, and "convex arc" is read geometrically, as the branch lying on one side of
each of its tangent lines, which is what the source's tangential property uses. The triangle-rate
coordinate of the discriminant curve is the one derived from the source's parametric
representation (III.10)–(III.13), which differs from its printed (III.14) in the factor of the
last term; `discriminantTriangleRate` records why.

The source states the convergence in law only for `M = 2` (its Theorem II.1); for a general order
it gives the limiting equation (Theorems II.2 and II.3). The source writes its fluctuation
assumption as `lim_N sup_{t ≤ T} E(η^N_t) = 0`, which holds trivially because `E(η^N_t) = 0` by
definition; its discussion uses the vanishing of the moments of `η^N_t`, so the hypothesis here is
the vanishing of `E|η^N_t|`. The source's recovery rate is positive. The source does not state the
existence or the uniqueness of the law `p N`, and does not prove the general-order hydrodynamic
limit, which it leaves to the reader as an induction on `M`.

Source: István Z. Kiss, Iacopo Iacopini, Péter L. Simon and Nicos Georgiou, "Insights from exact
social contagion dynamics on networks with higher-order structures", *Journal of Complex Networks*
11 (2023), cnad044, https://doi.org/10.1093/comnet/cnad044; numbering of arXiv:2309.12752,
Theorems II.1–II.3 and Propositions III.1–III.2 with Equations (III.2), (III.3), (III.8), (III.9)
and (III.14), https://doi.org/10.48550/arXiv.2309.12752. -/
theorem_wanted hydrodynamic_limit (M : ℕ) (hM : 1 ≤ M) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (γ T : ℝ) (hγ : 0 < γ) (hT : 0 < T) (p : ℕ → ℝ → ℕ → ℝ)
    (hp : ∀ N, IsInfectedLaw N M s γ (p N)) (mI : ℝ → ℝ)
    (hmean : TendstoUniformlyOn (fun N t => meanInfected N (p N) t / N) mI atTop (Set.Icc 0 T))
    (hfluct : TendstoUniformlyOn (fun N t => meanAbsFluctuation N (p N) t) 0 atTop
      (Set.Icc 0 T)) :
    (∀ t ∈ Set.Icc 0 T, ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) →
        Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), p N t k * f ((k : ℝ) / N)) atTop
          (𝓝 (f (mI t)))) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt mI (limitField M s γ (mI t)) (Set.Icc 0 T) t) ∧
    (∀ x : ℝ, limitField M s γ x = (s 1 - γ) * x +
        ∑ i ∈ Finset.Ico 1 M, (s (i + 1) / ((i + 1).factorial : ℝ) - s i / (i.factorial : ℝ)) *
          x ^ (i + 1) - s M / (M.factorial : ℝ) * x ^ (M + 1)) ∧
    (∀ lam mu : ℝ, 0 < lam → 0 < mu →
      (∀ x : ℝ, limitField 2 (pressures₂ lam mu) γ x =
          (lam - γ) * x + (mu / 2 - lam) * x ^ 2 - mu / 2 * x ^ 3) ∧
      (∀ x : ℝ, limitField 2 (pressures₂ lam mu) γ x =
          x * ((lam - γ) + (mu / 2 - lam) * x - mu / 2 * x ^ 2)) ∧
      (lam < -(mu / 2) + Real.sqrt (2 * mu * γ) →
        ∀ x : ℝ, 0 < x → limitField 2 (pressures₂ lam mu) γ x ≠ 0) ∧
      (-(mu / 2) + Real.sqrt (2 * mu * γ) < lam → γ < lam →
        ∃! x : ℝ, 0 < x ∧ limitField 2 (pressures₂ lam mu) γ x = 0) ∧
      (-(mu / 2) + Real.sqrt (2 * mu * γ) < lam → lam < γ → 2 * lam < mu →
        ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
          limitField 2 (pressures₂ lam mu) γ x₁ = 0 ∧ limitField 2 (pressures₂ lam mu) γ x₂ = 0 ∧
          (∀ x : ℝ, 0 < x → limitField 2 (pressures₂ lam mu) γ x = 0 → x = x₁ ∨ x = x₂) ∧
          0 < deriv (limitField 2 (pressures₂ lam mu) γ) x₁ ∧
          deriv (limitField 2 (pressures₂ lam mu) γ) x₂ < 0 ∧
          deriv (limitField 2 (pressures₂ lam mu) γ) 0 < 0)) ∧
    ∀ th : ℝ, 0 < th →
      (∀ lam mu x : ℝ, limitField 3 (pressures₃ lam mu th) γ x =
          (lam - γ) * x + (mu / 2 - lam) * x ^ 2 + (th / 6 - mu / 2) * x ^ 3 - th / 6 * x ^ 4) ∧
      (6 * γ < th → ∃ x ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (discriminantPairRate γ th) 0 x ∧
          HasDerivAt (discriminantTriangleRate γ th) 0 x) ∧
      (th < 6 * γ → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            0 ≤ ε * ((discriminantPairRate γ th y - discriminantPairRate γ th x) *
                deriv (discriminantTriangleRate γ th) x -
              (discriminantTriangleRate γ th y - discriminantTriangleRate γ th x) *
                deriv (discriminantPairRate γ th) x)) ∧
      (6 * γ < th → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
          0 < q.1 ∧ 0 < q.2 ∧ ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
            limitField 3 (pressures₃ q.1 q.2 th) γ x₁ = 0 ∧
            limitField 3 (pressures₃ q.1 q.2 th) γ x₂ = 0 ∧
            limitField 3 (pressures₃ q.1 q.2 th) γ x₃ = 0)

end WantedExt.Biology.Epidemiology.SimplicialSISHydrodynamicLimitWanted
