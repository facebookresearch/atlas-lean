/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.MenuSupportFunctions
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Density of differences of menu support functions
-/

namespace WantedExt.Economics.MenuSupportFunctionDifferences

open MathlibExt.Economics.MenuSupportFunctionsWanted

/-- **Differences of support functions are dense.** Let `Z` be a finite prize set with
at least two elements and let `U` be the compact sphere of zero-sum unit Euclidean utility
vectors. Let `H` consist of the continuous real-valued functions on `U` of the form
`s (σ_A - σ_B)`, where `s ≥ 0` and `A` and `B` are nonempty closed convex subsets of the
probability simplex on `Z`. Here `σ_A u` is the supremum of the expected utility over `A`.
Then `H` is a real linear subspace of `C(U, ℝ)`, is closed under pointwise maximum and minimum,
contains every constant function, and is dense for the supremum norm.

Sources:
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `ContinuousMap.sublattice_closure_eq_top`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/StoneWeierstrass.lean#L163-L166.
  For the lattice Stone–Weierstrass step.
- ATLAS-Lean,
 `MathlibExt.Economics.MenuSupportFunctionsWanted.menuSupportFunctions_mixture_union_singleton_ball`
  (`library/Domains/Economics/MenuSupportFunctions.lean`, lines 176–201), for the support functions
  of mixtures, unions, singleton menus, and balls.
- T. Sarver, *Anticipating regret: why fewer options may be better*,
  *Econometrica* 76(2) (2008), 263–305 (not read; unverified). -/
public theorem_wanted supportFunctionDifferences_dense (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z) :
    let H : Set C(tangentSphere Z, ℝ) :=
      {f | ∃ s : ℝ, 0 ≤ s ∧ ∃ A B : Set (Z → ℝ),
        A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ A ⊆ lotterySimplex Z ∧
        B.Nonempty ∧ IsClosed B ∧ Convex ℝ B ∧ B ⊆ lotterySimplex Z ∧
        ∀ u : tangentSphere Z, f u = s * (supportFunction Z A u - supportFunction Z B u)}
    (∃ V : Submodule ℝ C(tangentSphere Z, ℝ), (V : Set C(tangentSphere Z, ℝ)) = H) ∧
    (∀ f ∈ H, ∀ g ∈ H, f ⊔ g ∈ H ∧ f ⊓ g ∈ H) ∧
    (∀ c : ℝ, ContinuousMap.const (tangentSphere Z) c ∈ H) ∧
    Dense H

end WantedExt.Economics.MenuSupportFunctionDifferences
