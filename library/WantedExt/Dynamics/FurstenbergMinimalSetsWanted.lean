/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.AddCircle.Defs
public import MathlibExt.Dynamics.LaxApproximation

/-! # Minimal sets for doubling and tripling on the circle -/

@[expose] public section

namespace WantedExt.Dynamics.FurstenbergMinimalSetsWanted

open MathlibExt.Dynamics.LaxApproximationWanted.Dynamics.LaxApproximation (Torus)

/-- **Furstenberg's minimal-set theorem for doubling and tripling.** On the circle
`𝕋 = ℝ/ℤ`, let `D x = 2x` be doubling and `T x = 3x` be tripling. Let `M ⊆ 𝕋` be
nonempty and closed, forward-invariant under both maps (`D(M) ⊆ M` and `T(M) ⊆ M`),
and minimal with this property: no proper nonempty closed subset of `M` is
forward-invariant under both maps. Then `M` is a finite subset of `ℚ/ℤ`: `M` is finite
and every point of `M` is rational.
Here `Torus 1` is the circle `𝕋`, `2 • x` and `3 • x` are doubling and tripling, and
`x i = ↑↑q` for some `q : ℚ` says that the coordinate `x i` is the class of a rational.

Sources: Y. Benoist and F. Paulin, _Systèmes dynamiques élémentaires_, 2010, §3.4,
E.3.13, pp. 24–25,
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=24. -/
theorem_wanted furstenberg_minimal_sets
    (M : Set (Torus 1)) (hne : M.Nonempty) (hcl : IsClosed M)
    (hD : ∀ x ∈ M, 2 • x ∈ M) (hT : ∀ x ∈ M, 3 • x ∈ M)
    (hmin : ∀ N : Set (Torus 1), N ⊆ M → N.Nonempty → IsClosed N →
      (∀ x ∈ N, 2 • x ∈ N) → (∀ x ∈ N, 3 • x ∈ N) → N = M) :
    M.Finite ∧ ∀ x ∈ M, ∀ i : Fin 1, ∃ q : ℚ, x i = ((q : ℝ) : AddCircle (1 : ℝ))

end WantedExt.Dynamics.FurstenbergMinimalSetsWanted
