/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ReplicatorStability
public import Domains.Biology.Ecology.BoundaryESSStabilityReLtZero
public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LocalExtr
import Domains.Biology.Ecology.BishopCannings
import Domains.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero

/-!
# Stability hierarchy for fixed points of diploid selection

One locus with a finite set $\iota$ of alleles in a randomly mating diploid population, with a
fitness matrix $A$, where $A_{ij}$ is the fitness of genotype $ij$. Selection maps the allele
frequencies $x$ in the simplex $\Delta = \{x \mid x_i \ge 0, \sum_i x_i = 1\}$ (`simplex ι`) to
$f(x)$, where $f_i(x) = x_i m_i(x) / \pi(x)$, with the marginal fitness
$m_i(x) = \sum_j \frac{A_{ij} + A_{ji}}{2} x_j$ and the mean fitness $\pi(x) = x^{\top} A x$:
$f(x)$ is `diploidSelect x A` and $\pi(x)$ is `diploidMeanFitness x A`. For symmetric $A$ the
marginal fitness is $(A x)_i$ (`marginalFitness_of_symm`).

The module defines the fixed points of $f$, their linear stability, and the Nash stable strategies
of the matrix game $A$. Symmetric Nash equilibria are
`MathlibExt.Biology.Dynamics.Replicator.IsNash`, regular evolutionarily stable strategies are
`WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsRegularESS`, and stability and asymptotic
stability are `MathlibExt.Dynamics.FixedPointStability.IsLyapunovStableOn` and
`IsLocallyAsymptoticallyStableOn` for $f$ relative to $\Delta$. It states the stability hierarchy
`diploidSelect_stability_hierarchy`: for a symmetric fitness matrix with positive entries, strict
Nash stable ⊆ asymptotically stable ⊆ stable ⊆ Nash stable = linearly stable; the stable fixed
points are the local maxima of $\pi$ on $\Delta$ and the asymptotically stable ones its strict local
maxima; and the set of initial frequencies from which $f$ converges to a linearly unstable fixed
point is Lebesgue-null.

## Implementation notes

* `IsLinearlyStable` uses `WantedExt.Biology.WilsonCowanStabilityWanted.jacobian` of the formula
  for $f$ on all of $\mathbb{R}^{\iota}$.
  The source uses the Jacobian of $f$ in the coordinates left on the simplex after eliminating
  one coordinate $x_t$ with $x_t > 0$ (its Appendix A.1).
* The distance on $\iota \to \mathbb{R}$ in `IsLyapunovStableOn` and
  `IsLocallyAsymptoticallyStableOn` is that of the maximum norm
  $\lVert v \rVert = \max_i |v_i|$, the norm the source fixes in the notation paragraph of its §4.
* A set of initial frequencies counts as Lebesgue-null when deleting a coordinate $i_0$, for every
  $i_0 \in \iota$, maps it onto a Lebesgue-null subset of $\mathbb{R}^{\iota \setminus \{i_0\}}$.

## References

* [R. Mehta, I. Panageas, G. Piliouras, S. Yazdanbod, *The Complexity of Genetic Diversity*
  (§4 and §5)][mehta2015genetic]
-/

@[expose] public section

open Filter Topology MeasureTheory Matrix

namespace WantedExt.Biology.DiploidSelectionStabilityWanted

open MathlibExt.Biology.PopulationGenetics.Selection
open MathlibExt.Biology.Dynamics.Replicator (IsNash)
open MathlibExt.Dynamics.FixedPointStability (IsLyapunovStableOn IsLocallyAsymptoticallyStableOn)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex IsRegularESS)
open WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)

variable {ι : Type*} [Fintype ι]

/-- **Fixed point of diploid selection.** For a finite set $\iota$ of alleles and a fitness matrix
$A$, a fixed point is an allele frequency vector $x$ in the simplex, $x_i \ge 0$ and
$\sum_i x_i = 1$, with $f(x) = x$. Here $f_i(x) = x_i m_i(x) / x^{\top} A x$, with the marginal
fitness $m_i(x) = \sum_j \frac{A_{ij} + A_{ji}}{2} x_j$, which is $(A x)_i$ for symmetric $A$, is
the selection map (`diploidSelect x A`).

Source: introduced here, for the selection map $f$, after [R. Mehta, I. Panageas, G. Piliouras,
S. Yazdanbod, *The Complexity of Genetic Diversity* (§4.1, equation (1))][mehta2015genetic],
which takes a symmetric fitness matrix, with $f_i(x) = x_i (A x)_i / x^{\top} A x$. -/
def IsFixedPoint (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  x ∈ simplex ι ∧ Function.IsFixedPt (fun y => diploidSelect y A) x

/-- **Linearly stable fixed point of diploid selection.** For a finite set $\iota$ of alleles and
a fitness matrix $A$, let $f$ be the selection map, $f_i(x) = x_i m_i(x) / x^{\top} A x$ with the
marginal fitness $m_i(x) = \sum_j \frac{A_{ij} + A_{ji}}{2} x_j$ (`diploidSelect x A`). A fixed
point $x$ of $f$ (`IsFixedPoint`) is linearly stable when every complex eigenvalue of the Jacobian
matrix of $f$ at $x$, the matrix of partial derivatives $\partial f_i / \partial x_j$ of the
formula for $f$ on all of $\mathbb{R}^{\iota}$, has modulus at most $1$. A fixed point that is
not linearly stable is linearly unstable.

Source: introduced here, after [R. Mehta, I. Panageas, G. Piliouras, S. Yazdanbod, *The Complexity
of Genetic Diversity* (Definition 4.9)][mehta2015genetic], which takes a symmetric fitness matrix
and the Jacobian of $f$ in the coordinates left after eliminating one coordinate $x_t$ with
$x_t > 0$ (Appendix A.1). -/
def IsLinearlyStable [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  IsFixedPoint A x ∧
    ∀ μ ∈ spectrum ℂ ((jacobian (fun y => diploidSelect y A) x).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1

/-- **Nash stable strategy of a matrix game.** For a finite set $\iota$ of strategies and a matrix
$A$, a Nash stable strategy is a symmetric Nash equilibrium $x$ (`IsNash A x`: a mixed strategy
with $q^{\top} A x \le x^{\top} A x$ for every mixed strategy $q$) at which $y^{\top} A y \le 0$
for every $y$ in the tangent space of the face of $x$: every $y$ with $\sum_i y_i = 0$ and
$y_i = 0$ whenever $x_i = 0$.

Source: introduced here, after [R. Mehta, I. Panageas, G. Piliouras, S. Yazdanbod, *The Complexity
of Genetic Diversity* (Definitions 4.2 and 5.1, equation (2))][mehta2015genetic], which takes a
symmetric fitness matrix and asks the matrix $T(A, x)$ of §5.1 to be negative semidefinite. -/
def IsNashStable (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  IsNash A x ∧ ∀ y : ι → ℝ, ∑ i, y i = 0 → (∀ i, x i = 0 → y i = 0) → y ⬝ᵥ A *ᵥ y ≤ 0

-- The regular ESSs of a matrix game are exactly the strict symmetric Nash equilibria at which the
-- form `y ↦ y ⬝ᵥ A *ᵥ y` is negative definite on the tangent space of the face.
private theorem isRegularESS_iff (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsRegularESS A x ↔ IsNash A x ∧ (∀ i k, 0 < x i → x k = 0 → (A *ᵥ x) k < (A *ᵥ x) i) ∧
      ∀ y : ι → ℝ, y ≠ 0 → ∑ i, y i = 0 → (∀ i, x i = 0 → y i = 0) → y ⬝ᵥ A *ᵥ y < 0 := by
  -- At a symmetric Nash equilibrium the replicator field vanishes, so every strategy of the
  -- support earns the equilibrium payoff.
  have heq (h : IsNash A x) {i : ι} (hi : 0 < x i) : (A *ᵥ x) i = x ⬝ᵥ A *ᵥ x := by
    have h0 := congrFun
      (Domains.Biology.Ecology.EvolutionaryFolkTheorem.replicatorField_eq_zero_of_isNash h) i
    rw [WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.replicatorField_apply,
      Pi.zero_apply] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hi.ne')
  constructor
  · rintro ⟨hess, hoff, hdef⟩
    have hnash : IsNash A x := MathlibExt.Biology.Dynamics.Replicator.IsESS.isNash hess
    exact ⟨hnash, fun i k hi hk => (heq hnash hi).symm ▸ hoff k hk, hdef⟩
  · rintro ⟨hnash, hstrict, hdef⟩
    have hoff (k : ι) (hk : x k = 0) : (A *ᵥ x) k < x ⬝ᵥ A *ᵥ x := by
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := x) (by simp [hnash.1.2])
      exact (heq hnash hi) ▸ hstrict i k hi hk
    exact ⟨Domains.Biology.Ecology.BishopCannings.isESS_of_regular A x hnash.1
      (fun i hi => heq hnash hi) hoff
      (fun y hy hsum hsupp => hdef y hy hsum fun i hxi =>
        by_contra fun hyi => (hsupp i hyi).ne' hxi), hoff, hdef⟩

/-- **Stability hierarchy for fixed points of diploid selection.** Let $\iota$ be a finite set of
alleles, $A$ a symmetric fitness matrix with positive entries, $f_i(x) = x_i (A x)_i / \pi(x)$ the
diploid selection map on the simplex $\Delta$ ($x_i \ge 0$, $\sum_i x_i = 1$) and
$\pi(x) = x^{\top} A x$ the mean fitness. Call a point $x$:

* *strict Nash stable* if it is a regular evolutionarily stable strategy of $A$ (`IsRegularESS`):
  equivalently (derived here), a strict symmetric Nash equilibrium, where every strategy
  outside the support of $x$ earns strictly less against $x$ than the strategies of the support,
  at which $y^{\top} A y < 0$ for every nonzero $y$ in the tangent space of the face of $x$ (every
  $y$ with $\sum_i y_i = 0$ and $y_i = 0$ whenever $x_i = 0$);
* *Nash stable* if it is a symmetric Nash equilibrium at which $y^{\top} A y \le 0$ on that
  tangent space (`IsNashStable`);
* *stable* if it is a fixed point of $f$ such that for every $\varepsilon > 0$ there is
  $\delta > 0$ with $\lVert f^n(p) - x \rVert < \varepsilon$ for every $n$ and every $p \in \Delta$
  with $\lVert p - x \rVert < \delta$, in the maximum norm (`IsLyapunovStableOn` relative to
  $\Delta$);
* *asymptotically stable* if moreover $f^n(p) \to x$ for every $p \in \Delta$ close enough to $x$
  (`IsLocallyAsymptoticallyStableOn` relative to $\Delta$);
* *linearly stable* if it is a fixed point at which every eigenvalue of the Jacobian matrix of the
  formula for $f$ on all of $\mathbb{R}^{\iota}$ has modulus at most $1$ (`IsLinearlyStable`).

Then strict Nash stable points are asymptotically stable fixed points (and asymptotically stable
points are stable by definition), stable fixed points are Nash stable, and Nash stable and
linearly stable points coincide. A fixed point is stable if and only if it is a local maximum of
$\pi$ on $\Delta$, and asymptotically stable if and only if it is a strict local maximum of $\pi$
on $\Delta$. Moreover, the set of initial frequencies in $\Delta$ from which $f$ converges to a
linearly unstable fixed point has Lebesgue measure zero: for every allele $i_0$, deleting the
coordinate $i_0$ maps it onto a Lebesgue-null subset of $\mathbb{R}^{\iota \setminus \{i_0\}}$.

Source: [R. Mehta, I. Panageas, G. Piliouras, S. Yazdanbod, *The Complexity of Genetic
Diversity* (Definitions 4.3, 4.5, 4.6, 4.9 and 5.1; Lemma 5.2; Theorem 5.6; Theorem 4.7, which the
source credits to Lyubich's *Mathematical Structures in Population Genetics*, §9.4.7;
Theorem 4.10; Appendix A.1)][mehta2015genetic], which states the tangent-space conditions as
negative (semi)definiteness of a matrix $T(A, x)$, equivalent to them by its Lemma 5.2, and linear
stability with the Jacobian of its Appendix A.1. -/
theorem_wanted diploidSelect_stability_hierarchy [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hpos : ∀ i j, 0 < A i j) :
    (∀ x, IsRegularESS A x → IsFixedPoint A x ∧
      IsLocallyAsymptoticallyStableOn (fun y => diploidSelect y A) (simplex ι) x) ∧
    (∀ x, IsFixedPoint A x → IsLyapunovStableOn (fun y => diploidSelect y A) (simplex ι) x →
      IsNashStable A x) ∧
    (∀ x, IsNashStable A x ↔ IsLinearlyStable A x) ∧
    (∀ x, IsFixedPoint A x →
      (IsLyapunovStableOn (fun y => diploidSelect y A) (simplex ι) x ↔
        IsLocalMaxOn (fun y => diploidMeanFitness y A) (simplex ι) x)) ∧
    (∀ x, IsFixedPoint A x →
      (IsLocallyAsymptoticallyStableOn (fun y => diploidSelect y A) (simplex ι) x ↔
        ∀ᶠ y in 𝓝[simplex ι \ {x}] x, diploidMeanFitness y A < diploidMeanFitness x A)) ∧
    ∀ i₀ : ι, volume ((fun p (j : {j // j ≠ i₀}) => p j) ''
      {p | p ∈ simplex ι ∧ ∃ r, IsFixedPoint A r ∧ ¬ IsLinearlyStable A r ∧
        Tendsto (fun n : ℕ => (fun y => diploidSelect y A)^[n] p) atTop (𝓝 r)}) = 0

end WantedExt.Biology.DiploidSelectionStabilityWanted
