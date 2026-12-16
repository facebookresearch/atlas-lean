/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The finite classical Coulomb jellium energy

The jellium energy of `N` unit point charges `x₁, …, x_N` in `ℝ³`, placed in a uniform background
of density `-1` on a region `Ω` of volume `N`, is the sum of the Coulomb repulsions between distinct
points, minus the attraction between the points and the background, plus the self-energy of the
background.

## Main definitions

* `jelliumEnergyFormula`: the three-term energy, for any number of points, any region and any
  points.
* `MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted.jelliumEnergy`: the energy under
  the hypotheses of the jellium model, with its defining formula.

## Implementation notes

The integrals are Bochner integrals over `Ω` for the Lebesgue measure. The formula needs none of
the hypotheses on `N`, `Ω` and the points, so it is the general `jelliumEnergyFormula`, and
`jelliumEnergy` is its value with the defining equation, which holds by definition.

## References

* [M. Lewin, E. H. Lieb and R. Seiringer, *Floating Wigner crystal with no boundary charge
  fluctuations* (§II, equation (1), p. 2)][lewin2019floating]
* [X. Blanc and M. Lewin, *The Crystallization Conjecture: A Review* (§2.6, equation (36),
  p. 17)][blanc2015crystallization]
-/

@[expose] public section

namespace MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted

open MeasureTheory

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Energy of a finite classical Coulomb jellium configuration.** For a natural number $N$, a
set $\Omega \subseteq \mathbb{R}^3$ and points $x_1, \ldots, x_N \in \mathbb{R}^3$, this is
$$\sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|} - \sum_{i=1}^N \int_\Omega \frac{dy}{|x_i - y|}
+ \frac12 \int_\Omega \int_\Omega \frac{dy\,dz}{|y - z|},$$
where $|\cdot|$ is the Euclidean norm and the integrals are with respect to Lebesgue measure. No
condition is placed on $N$, $\Omega$ or the points: $1/0$ is read as $0$, so two coincident points
add $0$ to the first sum; an integral whose integrand is not integrable, for instance over all of
$\mathbb{R}^3$, is read as $0$; and when $\Omega$ is not measurable, the integrals over $\Omega$ are
taken over a measurable hull of $\Omega$: a measurable set containing it that has, inside every
measurable set, the same outer volume as $\Omega$.

Source: introduced here, for the energy of [M. Lewin, E. H. Lieb and R. Seiringer, *Floating Wigner
crystal with no boundary charge fluctuations* (§II, equation (1), p. 2)][lewin2019floating], which
is stated there for $N$ point charges in a background region of volume $N$, the density having
been scaled to $1$. -/
noncomputable def jelliumEnergyFormula (N : ℕ) (Ω : Set ℝ³) (x : Fin N → ℝ³) : ℝ :=
  ((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
    - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
    + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹))

-- The construction is `jelliumEnergyFormula`, which needs none of the hypotheses on `N`, `Ω` and
-- the points.
set_option linter.unusedVariables false in
/-- **Finite classical Coulomb jellium energy.** Let $N$ be a positive integer, let
$\Omega \subset \mathbb{R}^3$ be a bounded measurable region of volume $N$, and let
$x_1, \ldots, x_N$ be distinct points of $\mathbb{R}^3$. With unit point charges, a
background of density $-1$ on $\Omega$, and no kinetic energy, the jellium energy is
$E_{\mathrm{Jel}}(\Omega; x_1, \ldots, x_N) = \sum_{1 \le i < j \le N} |x_i - x_j|^{-1}
- \sum_{i=1}^N \int_\Omega |x_i - y|^{-1} \, dy
+ \frac12 \int_\Omega \int_\Omega |y - z|^{-1} \, dy \, dz$,
where $|\cdot|$ is the Euclidean norm and all integrals are with respect to Lebesgue
measure. The first sum excludes point self-interactions; the other terms are the
interaction of the points with the background and the self-energy of the background.

Sources: Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Floating Wigner crystal
with no boundary charge fluctuations*, Phys. Rev. B **100** (2019), 035127, §II,
equation (1), https://doi.org/10.1103/PhysRevB.100.035127; Xavier Blanc and Mathieu
Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015),
255–306, §2.6, equation (36), https://doi.org/10.4171/EMSS/13. -/
@[nolint unusedArguments]
noncomputable def jelliumEnergy (N : ℕ) (hN : 0 < N)
    (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (hΩvol : (volume Ω).toReal = N)
    (x : Fin N → ℝ³) (hx : Function.Injective x) :
    { E : ℝ //
      E = ((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
        - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
        + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) } :=
  ⟨jelliumEnergyFormula N Ω x, rfl⟩

end MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted
