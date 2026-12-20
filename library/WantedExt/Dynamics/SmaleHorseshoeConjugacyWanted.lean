/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.HyperbolicShadowing
public import MathlibExt.Dynamics.SymbolicDynamics.FullShift
public import WantedExt.Dynamics.SmaleHorseshoeMapWanted
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Separation.Basic

@[expose] public section

namespace WantedExt.Dynamics.SmaleHorseshoeConjugacyWanted

open Set
open WantedExt.Dynamics.SmaleHorseshoeMapWanted
open SymbolicDynamics.FullShift
open MathlibExt.Dynamics.HyperbolicShadowingWanted.Dynamics.HyperbolicShadowingProblem

/-- **Topological conjugacy of the Smale horseshoe to the two-shift.** Let `F` be an affine Smale
horseshoe map on $S = [0, 1]^2$ with expansion $\lambda > 2$, contraction $0 < \mu < 1/2$,
horizontal intervals `I` and vertical intervals `J`, and maximal invariant set
$\Lambda = \bigcap_{n \in \mathbb{Z}} F^n(S)$. Then there is a homeomorphism `T` of the plane whose
underlying map is `F` and under which $\Lambda$ is uniformly hyperbolic; $\Lambda$ is a Cantor set,
that is, it is compact, nonempty, perfect and totally disconnected; $\Lambda$ is `F`-invariant
($F(\Lambda) = \Lambda$); and $F|_\Lambda$ is topologically conjugate to the two-sided full shift on
two symbols: there is a homeomorphism $e\colon \Lambda \to \{0, 1\}^{\mathbb{Z}}$ with
$e(F(x)) = \sigma(e(x))$ whenever $x \in \Lambda$ and $F(x) \in \Lambda$ (hence for every
$x \in \Lambda$ by invariance), where $\sigma$ is the unit shift.

Sources: S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical
Society 73 (1967), no. 6, 747–817, Section I.5,
https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to
the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Proposition 2.5.1 and
Theorem 2.5.2, https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and P. Holmes,
Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields, Springer, 1983,
Theorem 5.1.1 and Theorem 5.2.2, https://doi.org/10.1007/978-1-4612-1140-2. -/
public theorem_wanted smale_horseshoe_conjugacy
    (lam mu : ℝ) (I J : Fin 2 → Set ℝ) (F : Equiv.Perm Plane)
    (hF : IsAffineSmaleHorseshoe lam mu I J F) :
    (∃ T : Plane ≃ₜ Plane, ⇑T = ⇑F ∧ IsHyperbolic T (maximalInvariantSet F)) ∧
    IsCompact (maximalInvariantSet F) ∧
    (maximalInvariantSet F).Nonempty ∧
    PerfectSpace ↥(maximalInvariantSet F) ∧
    TotallyDisconnectedSpace ↥(maximalInvariantSet F) ∧
    ⇑F '' maximalInvariantSet F = maximalInvariantSet F ∧
    ∃ e : ↥(maximalInvariantSet F) ≃ₜ FullShiftSpace 2,
      ∀ x : Plane, ∀ hx : x ∈ maximalInvariantSet F,
        ∀ hFx : ⇑F x ∈ maximalInvariantSet F,
          e ⟨⇑F x, hFx⟩ = unitShift 2 (e ⟨x, hx⟩)

end WantedExt.Dynamics.SmaleHorseshoeConjugacyWanted
