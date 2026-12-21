/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.LoopBreaking

/-!
# Detecting marginal equilibria by breaking a feedback loop

The equilibrium set is a connected smooth embedded manifold of the same dimension as
parameter space. A point records the equilibrium as well as the parameter; no single-valued
choice of an equilibrium is required. We test eigenvalues by evaluating the characteristic
polynomial and count them with algebraic multiplicity. Topological equivalence here compares
these counts, not conjugacy of flows.

The transfer function uses the unreduced determinant denominator in (8), as required by the
use of (A1) in Proposition 3. For the existence criterion we take the continuous enumeration
in (16) as part of the labelled hypothesis. The criterion detects an imaginary-axis eigenvalue,
not the additional genericity conditions for a saddle-node or Hopf bifurcation.

## References

* [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
  via a feedback loop breaking approach* (§§2–3, arXiv:0812.0256v2)][waldherr2009loop]
-/

public section

namespace Domains.Biology.SystemsBiology.LoopBreaking

open Polynomial

variable {n m : ℕ}

/-- The Jacobian at a closed-loop equilibrium is `A + BC`, with the derivatives of the
open system evaluated at the equilibrium input.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, Proposition 1)][waldherr2009loop]. -/
theorem_wanted jacobian_eq_closedLoop (S : Network n m) (ξ : S.equilibria) :
    S.jacobian ξ = (S.linearize ξ).closedLoop

/-- Off the spectrum of `A`, the scalar response is the quotient of the adjugate numerator
`kq` by the characteristic polynomial `r` of `A`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§§2.2–2.3, (8)–(9))][waldherr2009loop]. -/
theorem_wanted transfer_eq_div (L : Linearization n) (s : ℂ) (hs : aeval s L.A.charpoly ≠ 0) :
    L.transfer s = aeval s L.numerator / aeval s L.A.charpoly

/-- At an equilibrium, a complex number outside the open-loop spectrum is an eigenvalue of
the closed-loop Jacobian exactly when the open-loop gain there equals one.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.2, Lemma 1(i))][waldherr2009loop]. -/
theorem_wanted closedLoop_eigenvalue_iff (S : Network n m) (ξ : S.equilibria) (s : ℂ)
    (hs : aeval s (S.linearize ξ).A.charpoly ≠ 0) :
    aeval s (S.jacobian ξ).charpoly = 0 ↔ (S.linearize ξ).transfer s = 1

/-- Under (A1), zero is critical, negating any critical frequency gives a critical frequency,
and the critical set is finite unless it is the whole real line.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, Proposition 2)][waldherr2009loop]. -/
theorem_wanted criticalFrequencies_of_a1 (S : Network n m) (h₁ : A1 S.linearize)
    (ξ : S.equilibria) :
    0 ∈ (S.linearize ξ).criticalFrequencies ∧
    (∀ ω ∈ (S.linearize ξ).criticalFrequencies, -ω ∈ (S.linearize ξ).criticalFrequencies) ∧
    ((S.linearize ξ).criticalFrequencies = Set.univ ∨ (S.linearize ξ).criticalFrequencies.Finite)

/-- Under (A1), an imaginary eigenvalue `iω` of the original Jacobian gives a critical
frequency `ω` of the open loop, including when `ω = 0`.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, Proposition 3)][waldherr2009loop]. -/
theorem_wanted mem_criticalFrequencies_of_eigenvalue (S : Network n m) (h₁ : A1 S.linearize)
    (ξ : S.equilibria) (ω : ℝ) (he : aeval (Complex.I * ω) (S.jacobian ξ).charpoly = 0) :
    ω ∈ (S.linearize ξ).criticalFrequencies

/-- The absolute difference `α` between the pole and zero imbalances is constant on the
connected equilibrium manifold under (A1).

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, (14))][waldherr2009loop]. -/
theorem_wanted alpha_eq_of_a1 (S : Network n m) (hM : S.HasEquilibriumManifold)
    (h₁ : A1 S.linearize) (ξ η : S.equilibria) :
    (S.linearize ξ).alpha = (S.linearize η).alpha

/-- Under (A1) at least `α̃` distinct critical frequencies exist at each equilibrium. A finite
subset witnesses the bound even if every real frequency is critical. For `α = 0` the bound
is negative and imposes no constraint.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§2.3, Proposition 4, (15))][waldherr2009loop]. -/
theorem_wanted bound_le_card_criticalFrequencies (S : Network n m) (h₁ : A1 S.linearize)
    (ξ : S.equilibria) :
    ∃ t : Finset ℝ, (t : Set ℝ) ⊆ (S.linearize ξ).criticalFrequencies ∧
      (S.linearize ξ).criticalBound ≤ (t.card : ℤ)

/-- **Topological equivalence.** Assume (A1) on the connected equilibrium manifold. For two
hyperbolic equilibria with minimal critical sets, the Jacobians agree in both their stable
and unstable eigenvalue counts exactly when the two numbers of critical frequencies with
gain strictly greater than one agree. Minimality elsewhere is not required.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§3.1, Definition 4, (17), Theorem 1)][waldherr2009loop]. -/
theorem_wanted equivalent_iff_beta_eq (S : Network n m) (hM : S.HasEquilibriumManifold)
    (h₁ : A1 S.linearize) (ξ η : S.equilibria)
    (hξ : Hyperbolic (S.jacobian ξ)) (hη : Hyperbolic (S.jacobian η))
    (hminξ : (S.linearize ξ).IsMinimal) (hminη : (S.linearize η).IsMinimal) :
    halfPlaneCounts (S.jacobian ξ).charpoly = halfPlaneCounts (S.jacobian η).charpoly ↔
      (S.linearize ξ).beta = (S.linearize η).beta

/-- **Existence of a bifurcation candidate.** Assume (A1) and (A2) with continuous labels
on the connected equilibrium manifold. Some Jacobian has an imaginary-axis eigenvalue iff,
for one and the same label, the real gain is at most one at one equilibrium and at least
one at another. The two witnesses may coincide; zero frequency is allowed.

Source: [S. Waldherr and F. Allgöwer, *Searching bifurcations in high-dimensional parameter space
via a feedback loop breaking approach* (§3.2, Theorem 2, (18))][waldherr2009loop]. -/
theorem_wanted exists_marginal_iff (S : Network n m) (hM : S.HasEquilibriumManifold)
    (h₁ : A1 S.linearize) {k : ℕ} (ω : Fin k → S.equilibria → ℝ) (h₂ : A2 S.linearize ω) :
    (∃ ξ : S.equilibria, ∃ w : ℝ, aeval (Complex.I * w) (S.jacobian ξ).charpoly = 0) ↔
      ∃ ξ η : S.equilibria, ∃ i : Fin k,
        ((S.linearize ξ).transfer (Complex.I * ω i ξ)).re ≤ 1 ∧
          1 ≤ ((S.linearize η).transfer (Complex.I * ω i η)).re

end Domains.Biology.SystemsBiology.LoopBreaking
