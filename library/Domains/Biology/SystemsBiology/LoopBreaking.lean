/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A scalar feedback loop in a biochemical network

We cut the loop at a scalar signal, keeping both the state and the parameters in the
base point of the linearization. The denominator is the **whole** open-loop characteristic
polynomial. The numerator includes the gain, so its degree under (A1) is the degree of
the source's `q`.

## References

* [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
  via a feedback loop breaking approach* (§§2–3)][waldherr2009loop]
-/

public section

noncomputable section

namespace Domains.Biology.SystemsBiology.LoopBreaking

open Matrix Polynomial

variable {n m : ℕ}

section Model

open scoped ContDiff Manifold

/-- A smooth open-loop field with one real input, an output from the state, and a set of
admissible parameters. Feeding the output back into the input defines the original field.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§§2.1–2.2, Definition 1)][waldherr2009loop]. -/
structure Network (n m : ℕ) where
  /-- Allowed parameter vectors. -/
  parameters : Set (Fin m → ℝ)
  /-- State velocity as a function of the state, scalar input and parameters. -/
  f : (Fin n → ℝ) × ℝ × (Fin m → ℝ) → Fin n → ℝ
  /-- Scalar feedback signal. -/
  h : (Fin n → ℝ) → ℝ
  /-- Joint smoothness on the parameter domain, with state and input unrestricted. -/
  smooth_f : ContDiffOn ℝ ∞ f (Set.univ ×ˢ Set.univ ×ˢ parameters)
  /-- Smoothness of the output map. -/
  smooth_h : ContDiff ℝ ∞ h

/-- Real coefficients of the open-loop variation equations `z' = A z + B u`, `y = C z`,
with the single column and row stored as vectors.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, (6))][waldherr2009loop]. -/
structure Linearization (n : ℕ) where
  /-- State matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input column. -/
  B : Fin n → ℝ
  /-- Output row. -/
  C : Fin n → ℝ

namespace Network

variable (S : Network n m)

/-- The closed-loop velocity at parameter `p` and state `x`, obtained by imposing `u = h(x)`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, (4))][waldherr2009loop]. -/
def field (p : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := S.f (x, S.h x, p)

/-- The set `M` of all state–parameter pairs with admissible parameter and zero closed-loop
velocity. Several equilibria can have the same parameter.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.1, (1)–(3))][waldherr2009loop]. -/
def equilibria : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {ξ | ξ.2 ∈ S.parameters ∧ S.field ξ.2 ξ.1 = 0}

/-- The equilibrium set is connected and carries a smooth `m`-manifold structure for which
its inclusion in state–parameter space is a smooth embedding.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.1, (2)–(3))][waldherr2009loop]. -/
def HasEquilibriumManifold : Prop :=
  IsConnected S.equilibria ∧ ∃ _ : ChartedSpace (Fin m → ℝ) S.equilibria,
    IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ S.equilibria ∧
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, (Fin n → ℝ) × (Fin m → ℝ)) ∞
      (Subtype.val : S.equilibria → (Fin n → ℝ) × (Fin m → ℝ))

/-- Differentiate the original field in the state variables at an equilibrium, fixing `p`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, Proposition 1)][waldherr2009loop]. -/
def jacobian (ξ : S.equilibria) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (S.field ξ.val.2) ξ.val.1).toLinearMap

/-- At `(x,p)`, differentiate `f` separately in state and input at `(x,h(x),p)` and take
the output differential at `x` in the coordinate basis.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, (5)–(6))][waldherr2009loop]. -/
def linearize (ξ : S.equilibria) : Linearization n :=
  let x := ξ.val.1
  let p := ξ.val.2
  { A := LinearMap.toMatrix' (fderiv ℝ (fun z => S.f (z, S.h x, p)) x).toLinearMap
    B := fderiv ℝ (fun u => S.f (x, u, p)) (S.h x) 1
    C := fun j => fderiv ℝ S.h x (Pi.single j 1) }

end Network

end Model

/-- Numbers of complex roots in the open left and right half-planes, respectively, with
multiplicity. The zero polynomial gives `(0,0)` by convention.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (14); §3.1, Definition 4)][waldherr2009loop]. -/
def halfPlaneCounts (p : ℝ[X]) : ℕ × ℕ :=
  (((p.aroots ℂ).filter fun z => z.re < 0).card, ((p.aroots ℂ).filter fun z => 0 < z.re).card)

/-- Hyperbolicity means no complex root of the characteristic polynomial on the imaginary axis.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§§2.2, 3.1, Definition 4)][waldherr2009loop]. -/
def Hyperbolic (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ω : ℝ, aeval (Complex.I * ω) J.charpoly ≠ 0

namespace Linearization

variable (L : Linearization n)

/-- Closing the linearized loop adds the outer product of the input column and output row.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, (7))][waldherr2009loop]. -/
def closedLoop : Matrix (Fin n) (Fin n) ℝ := L.A + vecMulVec L.B L.C

/-- Complex gain `C (sI − A)⁻¹ B`. The matrix inverse returns zero for a singular matrix;
the frequency response is used only away from the open-loop spectrum.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, (8))][waldherr2009loop]. -/
def transfer (s : ℂ) : ℂ :=
  (fun i => (L.C i : ℂ)) ⬝ᵥ ((s • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)⁻¹ *ᵥ
    fun i => (L.B i : ℂ))

/-- The real polynomial `kq` in adjugate form, with denominator `r = det(XI − A)`.
Neither polynomial is reduced by common factors.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§§2.2–2.3, (8)–(10))][waldherr2009loop]. -/
def numerator : ℝ[X] :=
  (Polynomial.C ∘ L.C) ⬝ᵥ (L.A.charmatrix.adjugate *ᵥ (Polynomial.C ∘ L.B))

/-- Real frequencies in the domain of the response where the gain is real.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, Definition 2)][waldherr2009loop]. -/
def criticalFrequencies : Set ℝ :=
  {ω | aeval (Complex.I * ω) L.A.charpoly ≠ 0 ∧ (L.transfer (Complex.I * ω)).im = 0}

/-- Absolute difference `|(p₊ − p₋) − (z₊ − z₋)|` of the pole and zero imbalances. The plus
sign denotes the right half-plane, the minus sign the left, and common roots count in both
polynomials.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (14))][waldherr2009loop]. -/
def alpha : ℕ :=
  let p := halfPlaneCounts L.A.charpoly
  let z := halfPlaneCounts L.numerator
  ((p.2 : ℤ) - p.1 + z.1 - z.2).natAbs

/-- The proposed lower bound `α̃` on the number of distinct critical frequencies: `α` for odd
`α`, and `α − 1` otherwise. In particular the bound is `−1`, not zero, when `α = 0`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (15))][waldherr2009loop]. -/
def criticalBound : ℤ := if Even L.alpha then (L.alpha : ℤ) - 1 else L.alpha

/-- Minimality requires a finite set of critical frequencies with cardinality exactly `α̃`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, Definition 3)][waldherr2009loop]. -/
def IsMinimal : Prop :=
  L.criticalFrequencies.Finite ∧ (L.criticalFrequencies.ncard : ℤ) = L.criticalBound

/-- Count distinct critical frequencies with real gain strictly above one, counting both
signs. This natural count is zero for an infinite subset; we use it under minimality.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§3.1, (17))][waldherr2009loop]. -/
def beta : ℕ :=
  {ω ∈ L.criticalFrequencies | 1 < (L.transfer (Complex.I * ω)).re}.ncard

end Linearization

variable {ι : Type*} (D : ι → Linearization n)

/-- Assumption (A1): the numerator and open-loop characteristic polynomial are nonzero
at every imaginary argument and their degrees do not vary across the family.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (A1), (9)–(10))][waldherr2009loop]. -/
def A1 : Prop :=
  (∀ ξ (ω : ℝ), aeval (Complex.I * ω) (D ξ).numerator ≠ 0 ∧
    aeval (Complex.I * ω) (D ξ).A.charpoly ≠ 0) ∧
  ∀ ξ η, (D ξ).numerator.degree = (D η).numerator.degree ∧
    (D ξ).A.charpoly.degree = (D η).A.charpoly.degree

/-- (A2) with consistent labels: minimality everywhere, and continuous real functions
whose values at each point enumerate the critical frequencies without repetitions.
Thus the common number `k` of labels is `α̃`, with indices starting at zero.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (A2), (16))][waldherr2009loop]. -/
def A2 [TopologicalSpace ι] {k : ℕ} (ω : Fin k → ι → ℝ) : Prop :=
  (∀ ξ, (D ξ).IsMinimal) ∧ (∀ i, Continuous (ω i)) ∧
    ∀ ξ, Set.BijOn (fun i => ω i ξ) Set.univ (D ξ).criticalFrequencies

end Domains.Biology.SystemsBiology.LoopBreaking
