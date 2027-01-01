/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wandering components of the interior of K⁺ for polynomial diffeomorphisms of ℂ² (Milnor)

Bielefeld (ed.), Conformal Dynamics Problem List (Stony Brook, 1990), §4 Stable regions for complex
Hénon type maps (Milnor), Question 1: for a polynomial diffeomorphism `f` of `ℂ²` with Jacobian `δ`,
a component `U` of the interior of the set `K⁺(f)` of points with bounded forward orbit, and a limit
`g` of a convergent subsequence of iterates on `U`: can `U` be a wandering component (then `|δ| <
1`)? Can the rank of `g` be zero or one? Can `U` be bounded, unbounded of finite volume, or of
infinite volume?

Proved targets (`existsWanderingComponentRankZero_holds`) are re-exported via the module
header above.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079ExistsWanderingComponentRankZeroHolds

@[expose] public section

namespace MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted

/-!
Source: B. Bielefeld (ed.), Conformal Dynamics Problem List (Stony Brook, 1990), arXiv:math/9201271,
§4 Stable regions for complex Hénon type maps (J. Milnor), Question 1,
https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath record UM-05300079
(`AMR-052-0079`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`ℂ²` is `Fin 2 → ℂ`. A polynomial diffeomorphism is a polynomial map with a polynomial inverse.
`K⁺(f)` is the set of points with bounded forward orbit; a wandering component is a connected
component of its interior whose forward images are pairwise disjoint (Berger and Biebler: a Fatou
component of a polynomial automorphism of `ℂ²` is either the escaping set or a component of the
interior of `K⁺`). The rank-zero case is stated as the cited property `diam fⁿ(K) → 0` for every
compact `K ⊆ U`, which makes every limit `g` of a convergent subsequence constant on the connected
set `U`. The rank-one case and the questions on boundedness and volume are not settled by the cited
work and are not formalized.
-/

open Filter Topology

/-- Milnor, Question 1, first part: some polynomial diffeomorphism of `ℂ²` has a wandering component
of the interior of `K⁺`. -/
def existsWanderingComponent : Prop :=
  ∃ f U, IsPolynomialAutomorphism f ∧ IsWanderingComponent f U

/--
Resolved true: Berger and Biebler (Theorem A) construct polynomial automorphisms `(z, w) ↦ (z⁶ +
Σ_{i≤4} p_i z^i - w, b z)` of `ℂ²` with a wandering Fatou component, which is a wandering component
of the interior of `K⁺`. Source: B. Bielefeld (ed.), Conformal Dynamics Problem List (Stony Brook,
1990), arXiv:math/9201271, §4 Stable regions for complex Hénon type maps (J. Milnor), Question 1,
https://www.math.stonybrook.edu/open-problems-dynamical-systems; resolution: P. Berger and S.
Biebler, Emergence of wandering stable components, J. Amer. Math. Soc. 36 (2023), 397-482;
arXiv:2001.08649, Theorem A: for every sufficiently small real b ≠ 0 there is a nonempty open P_b ⊂
ℝ⁵ such that for a dense set of p ∈ P_b the polynomial automorphism f_p(z, w) = (z⁶ + Σ_{i≤4} p_i
z^i - w, b z) of ℂ² has a wandering Fatou component C, and (2) diam f_p^n(C') → 0 for every compact
C' ⋐ C; §0.1 notes that such a Fatou component is a component of the interior of K⁺ and that Theorem
A answers the existence problem of Bedford and Smillie (1991), https://doi.org/10.1090/jams/1005.
-/
public theorem_wanted existsWanderingComponent_holds : existsWanderingComponent

end MathlibExt.Dynamics.HenonWanderingStableComponentAMR52Problem0079Wanted
