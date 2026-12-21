/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Geometry.Euclidean.BarJointRigidity

/-!
# Generic rigidity theorems for bar-joint frameworks

This module records three established results about generic bar-joint frameworks in `ℝ^d`,
stated with the definitions of `MathlibExt.Geometry.Euclidean.BarJointRigidity`; their proofs
are deferred.

* `finite_distanceMatrices_strict_iff`: for a finite vertex type `V`, a generic configuration
  `ρ : V → ℝ^d`, a graph `G` on `V` and bounds `a i j < dist (ρ i) (ρ j) < b i j` in `EReal`
  for every pair of vertices, the realizations equivalent to `ρ` that also satisfy all these
  strict inequalities have finitely many distance matrices exactly when all realizations
  equivalent to `ρ` do.
* `le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid`: for `d ≥ 1`, a generically
  globally `d`-rigid graph on a finite vertex type with at least `d + 2` vertices has at least
  `d |V| - (d + 1).choose 2 + 1` edges.
* `isGenericallyGloballyRigid_iff_exists_stress`: for `d ≥ 1` and a graph on a finite vertex
  type with at least `d + 2` vertices, generic global `d`-rigidity holds exactly when some
  generic configuration, and exactly when every generic configuration, has an equilibrium
  stress whose stress matrix has rank `|V| - d - 1`.

## References

* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  Proposition 4.2, Lemma 4.4 and Theorem 4.5.
* B. Hendrickson, *Conditions for unique graph realizations*, SIAM J. Comput. **21** (1992),
  65–84.
* R. Connelly, *Generic global rigidity*, Discrete Comput. Geom. **33** (2005), 549–563.
* S. J. Gortler, A. D. Healy and D. P. Thurston, *Characterizing generic global rigidity*,
  Amer. J. Math. **132** (2010), 897–939.
-/

@[expose] public section

open MathlibExt.Geometry.Rigidity

namespace MathlibExt.Geometry.BarJointRigidityWanted

/-- **Strict inequalities do not restore rigidity.** Let `V` be finite, `d : ℕ`, `G` a graph
on `V`, `ρ : V → ℝ^d` a generic configuration, and `a b : V → V → EReal` bounds with
`a i j < dist (ρ i) (ρ j) < b i j` for all vertices `i j`. Then the realizations
`q : V → ℝ^d` equivalent to `ρ` with `a i j < dist (q i) (q j) < b i j` for all `i j` have
finitely many distance matrices `fun i j ↦ dist (q i) (q j)` exactly when the realizations
equivalent to `ρ` have finitely many distance matrices.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Proposition 4.2. -/
public theorem_wanted finite_distanceMatrices_strict_iff {V : Type*} [Finite V] {d : ℕ}
    (G : SimpleGraph V) (ρ : V → EuclideanSpace ℝ (Fin d)) (hρ : IsGenericConfiguration ρ)
    (a b : V → V → EReal)
    (hab : ∀ i j, a i j < dist (ρ i) (ρ j) ∧ (dist (ρ i) (ρ j) : EReal) < b i j) :
    ((fun q : V → EuclideanSpace ℝ (Fin d) ↦ fun i j ↦ dist (q i) (q j)) ''
        {q | IsEquivalentFramework G ρ q ∧
          ∀ i j, a i j < dist (q i) (q j) ∧ (dist (q i) (q j) : EReal) < b i j}).Finite ↔
      ((fun q : V → EuclideanSpace ℝ (Fin d) ↦ fun i j ↦ dist (q i) (q j)) ''
        {q | IsEquivalentFramework G ρ q}).Finite

/-- **Edge count of generically globally rigid graphs.** Let `d ≥ 1` and let `G` be a graph on
a finite vertex type `V` with at least `d + 2` vertices. If `G` is generically globally
`d`-rigid, then `d |V| + 1 ≤ |E| + (d + 1).choose 2`, that is,
`|E| ≥ d |V| - (d + 1).choose 2 + 1`.

Source: B. Hendrickson, *Conditions for unique graph realizations*, SIAM J. Comput. **21**
(1992), 65–84, as stated in S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon,
arXiv:2407.10700 (2024), Lemma 4.4. -/
public theorem_wanted le_card_edgeFinset_add_choose_of_isGenericallyGloballyRigid
    {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 1 ≤ d)
    (hV : d + 2 ≤ Fintype.card V) (hG : IsGenericallyGloballyRigid d G) :
    d * Fintype.card V + 1 ≤ G.edgeFinset.card + (d + 1).choose 2

/-- **Stress-matrix characterization of generic global rigidity.** Let `d ≥ 1` and let `G` be
a graph on a finite vertex type `V` with at least `d + 2` vertices. Then `G` is generically
globally `d`-rigid exactly when some generic configuration `ρ : V → ℝ^d` has an equilibrium
stress `ω` whose stress matrix has rank `|V| - d - 1`, and also exactly when every generic
configuration has such an equilibrium stress.

Source: R. Connelly, *Generic global rigidity*, Discrete Comput. Geom. **33** (2005),
549–563, and S. J. Gortler, A. D. Healy and D. P. Thurston, *Characterizing generic global
rigidity*, Amer. J. Math. **132** (2010), 897–939, as stated in S. Dewar, G. Grasegger,
K. Kubjas, F. Mohammadi and A. Nixon, arXiv:2407.10700 (2024), Theorem 4.5. -/
public theorem_wanted isGenericallyGloballyRigid_iff_exists_stress {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} (G : SimpleGraph V) (hd : 1 ≤ d)
    (hV : d + 2 ≤ Fintype.card V) :
    (IsGenericallyGloballyRigid d G ↔
      ∃ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ ∧
        ∃ ω : V → V → ℝ, IsEquilibriumStress G ρ ω ∧
          (stressMatrix ω).rank = Fintype.card V - d - 1) ∧
    (IsGenericallyGloballyRigid d G ↔
      ∀ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ →
        ∃ ω : V → V → ℝ, IsEquilibriumStress G ρ ω ∧
          (stressMatrix ω).rank = Fintype.card V - d - 1)

end MathlibExt.Geometry.BarJointRigidityWanted
