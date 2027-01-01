/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace WantedExt.StatisticalMechanics

/-- For natural numbers $d,N$ and corners $a,b\in\mathbb R^d$, the configuration box is the set of
ordered $N$-tuples $x$ such that $a_k\le x_{ik}\le b_k$ for every particle $i$ and coordinate $k$.
-/
def radialConfigurationBox (d N : ℕ) (a b : EuclideanSpace ℝ (Fin d)) :
    Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i k, x i k ∈ Set.Icc (a k) (b k)}

/-- The Lebesgue volume of the one-particle box. -/
noncomputable def radialBoxVolume (d : ℕ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Icc (a k) (b k)}).toReal

/-- In dimension $d$, these are six functions, with no laws imposed. For a radial potential on
nonnegative distances taking real values or $+\infty$, the energy maps an ordered particle
configuration to a real value or $+\infty$, the weight also takes a real inverse temperature and
returns a real value, and the partition takes the inverse temperature, a particle count and two box
corners and returns a value in $[0,+\infty]$. A second partition has the same arguments for a
real-valued potential and returns a real value. The particle-count function takes a real density and
two box corners and returns a natural number. The normalized-log function takes a real-valued
partition family indexed by a real scale and natural count, a scale-indexed pair of box corners, a
real density, a real denominator family with the same indices and a real coefficient, and returns a
real value. -/
structure CanonicalRadialGibbsData (d : ℕ) where
  energy : (ℝ≥0 → WithTop ℝ) → (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) → WithTop ℝ
  weight : (ℝ≥0 → WithTop ℝ) → ℝ → (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ
  partition : (ℝ≥0 → WithTop ℝ) → ℝ → ℕ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞
  finitePartition : (ℝ≥0 → ℝ) → ℝ → ℕ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  particleCount : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ
  normalizedLogLimit : (ℝ → ℕ → ℝ) →
    (ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ →
    (ℝ → ℕ → ℝ) → ℝ → ℝ

/-- **Radial Gibbs data with an extended partition integral and a normalized-log operator.** Supply
the configurational ensemble in every finite Euclidean dimension $d$. Its configurations are ordered
position tuples with product Lebesgue measure; its energy is the sum, over unordered pairs of
distinct labels, of the radial potential at their Euclidean distance. For positive inverse
temperature $\beta$ the weight is $\exp(-\beta E)$ at finite energy $E$ and zero at positive
infinite energy. If the potential is $+\infty$ at every radius strictly below a nonnegative radius
$r$, then at positive inverse temperature any configuration with two distinct labels at distance
strictly less than $r$ has zero weight. The partition integral over $N$ particles has the factor
$1/N!$ and includes no momentum variables.

The extended partition is a nonnegative Lebesgue integral, so it may be infinite. The finite
potential variant also records the source's real integral. Its potential is defined on all
nonnegative distances, including zero: lifting a finite potential does not introduce a collision
exception. In dimension three its coordinate cube of side length $L$ is $[0,L]^3$.

Particle counts are the natural floor of density times box volume. `normalizedLogLimit` records
limits of $c\log Z/A$ for a partition family $Z$, with the endpoint's coefficient `c` and
denominator `A` left explicit. For a cube of nonnegative side length $L$, take the corners $0$ and
$(L,\dots,L)\in\mathbb R^d$; the volume denominator is $L^d$, and the particle denominator is `N`.
For free energy the coefficient is $-1/\beta$; this parameterization also retains other endpoint
coefficients. `limUnder` records a limiting function without asserting that a thermodynamic limit
exists. The finite-potential formulas hold for every real-valued potential, hence in particular for
bounded potentials.

Sources: the definitions in `ComparatorChallenges/ContinuumTransition.lean`, lines 10–45,
`ComparatorChallenges/RadialDensityInterval.lean`, lines 12–55, and
`ComparatorChallenges/RadialTransition.lean`, lines 12–55, in
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean .

Sources: The only source given for this statement is OpenAI's published material (the openai/math
repository at revision 3344da59), which we have not read; we have not checked the statement against
a source. -/
def_wanted canonicalRadialGibbsWeight :
    { M : (d : ℕ) → CanonicalRadialGibbsData d //
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (N : ℕ)
          (x : Fin N → EuclideanSpace ℝ (Fin d)),
        (M d).energy φ N x =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), φ (nndist (x i) (x j))) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (M d).weight φ β N x =
            match (M d).energy φ N x with
            | ⊤ => 0
            | (e : ℝ) => Real.exp (-β * e)) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (a b : EuclideanSpace ℝ (Fin d)),
          (M d).partition φ β N a b =
            (∫⁻ x in radialConfigurationBox d N a b,
              ENNReal.ofReal ((M d).weight φ β N x) ∂volume) / (N.factorial : ℝ≥0∞)) ∧
      (∀ (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (r : ℝ≥0),
        (∀ s < r, φ s = ⊤) → ∀ (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (∃ i j : Fin N, i < j ∧ nndist (x i) (x j) < r) →
            (M d).weight φ β N x = 0) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (N : ℕ)
          (x : Fin N → EuclideanSpace ℝ (Fin d)),
        (M d).energy (fun r => (v r : WithTop ℝ)) N x =
          ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            v (nndist (x i) (x j)) : ℝ) : WithTop ℝ)) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)),
          (M d).weight (fun r => (v r : WithTop ℝ)) β N x =
            Real.exp (-β *
              ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                v (nndist (x i) (x j)))) ∧
      (∀ (d : ℕ) (v : ℝ≥0 → ℝ) (β : ℝ), 0 < β →
        ∀ (N : ℕ) (a b : EuclideanSpace ℝ (Fin d)),
          (M d).finitePartition v β N a b =
            (∫ x in radialConfigurationBox d N a b,
              Real.exp (-β *
                ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                  v (nndist (x i) (x j))) ∂volume) / (N.factorial : ℝ)) ∧
      (∀ (d : ℕ) (ρ : ℝ) (a b : EuclideanSpace ℝ (Fin d)),
        (M d).particleCount ρ a b = ⌊ρ * radialBoxVolume d a b⌋₊) ∧
      (∀ (d : ℕ) (ρ L : ℝ), 0 ≤ L →
        (M d).particleCount ρ 0 (WithLp.toLp 2 (fun _ : Fin d => L)) = ⌊ρ * L ^ d⌋₊) ∧
      (∀ (d : ℕ) (Z : ℝ → ℕ → ℝ)
          (B : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          (ρ : ℝ) (A : ℝ → ℕ → ℝ) (c : ℝ),
        (M d).normalizedLogLimit Z B ρ A c =
          (atTop : Filter ℝ).limUnder (fun L =>
            let N := (M d).particleCount ρ (B L).1 (B L).2
            c * Real.log (Z L N) / A L N)) }

end WantedExt.StatisticalMechanics
