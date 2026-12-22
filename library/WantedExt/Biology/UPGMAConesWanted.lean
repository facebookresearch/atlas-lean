/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.UPGMACones
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Facets, extreme rays and regions of UPGMA cones

Target statements about the UPGMA cones `upgmaCone π` of maximal chains `π` of partitions of a
finite set of taxa (`CSLibExt.Bioinformatics.Phylogenetics.UPGMACones`, where
`upgmaCone_polyhedral` proves that each is a pointed polyhedral cone cut out by the step
inequalities):

* `exists_ncard_facets_upgmaCone_le`: a UPGMA cone on `n` taxa has `O(n³)` facets;
* `isExtreme_ray_upgmaCone_iff`: its extreme rays are spanned by the induced vectors of the
  traversals of the partitions `π s`, `2 ≤ s ≤ n`, of the chain;
* `ncard_extremeRays_upgmaCone`: it has `∑ s ∈ [2, n], ∏ B ∈ π s, |B| ^ (s - 1)` extreme rays, and
  `exists_pow_le_ncard_extremeRays_upgmaCone`: exponentially many;
* `ncard_extremeRays_upgmaCone_le_of_isCombChain`: comb chains have the fewest extreme rays;
* `exists_not_convex_upgmaRegion`: UPGMA regions of trees are not convex in general;
* `exists_not_isExtreme_upgmaCone_inter`: two UPGMA cones on four taxa can meet in a set that is
  not a face of one of them (the source's proof that the cones do not form a fan).

An extreme ray of a set `K` of functions `X → X → ℝ` is a ray `{t • v | t ≥ 0}`, `v ≠ 0`, that is
an extreme subset of `K` (Mathlib's `IsExtreme`), and a facet is a nonempty convex extreme subset
whose linear span has dimension one less than that of `K`.

## References

* [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones*][davidson2012upgma]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.UPGMACones

/-- **UPGMA cones have $O(n^3)$ facets.** There is a constant $c$ such that, for every finite set
$X$ of $n$ taxa and every maximal chain $\pi$ of partitions of $X$, the UPGMA cone
$\mathcal{P}(\pi)$ has at most $c\,n^3$ facets. A facet is a nonempty convex extreme subset (a
face) of $\mathcal{P}(\pi)$ whose linear span has dimension one less than that of
$\mathcal{P}(\pi)$.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Proposition 3.3,
p. 5; Theorem 3.1, p. 4)][davidson2012upgma]. -/
theorem_wanted exists_ncard_facets_upgmaCone_le :
    ∃ c : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X] (π : ℕ → Finset (Finset X)),
      IsMaximalChain π →
        {F : Set (X → X → ℝ) | F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ (upgmaCone π) F ∧
          Module.finrank ℝ (Submodule.span ℝ F) + 1 =
            Module.finrank ℝ (Submodule.span ℝ (upgmaCone π))}.ncard ≤
          c * Fintype.card X ^ 3

/-- **Extreme rays of UPGMA cones.** Let $\pi_n \lessdot \cdots \lessdot \pi_1$ be a maximal
chain of partitions of a finite set $X$ of $n$ taxa, $\pi_s$ having $s$ blocks. A function
$v : X \times X \to \mathbb{R}$ is nonzero and spans an extreme ray $\{t v : t \ge 0\}$ of the
UPGMA cone $\mathcal{P}(\pi)$ (a ray that is an extreme subset of the cone) exactly when $v$ is a
positive multiple of the induced vector $v(F)$ of a traversal $F$ of some $\pi_s$ with
$2 \le s \le n$. Here a traversal of $\pi_s$ consists of one pair $\{x, y\}$ with $x \in B$ and
$y \in B'$ for each two distinct blocks $B \ne B'$ of $\pi_s$, and $v(F)(x, y) = |B_x|\,|B_y|$
when $\{x, y\} \in F$, where $B_x$ and $B_y$ are the blocks of $\pi_s$ containing $x$ and $y$,
and $v(F)(x, y) = 0$ otherwise.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Theorem 3.6,
p. 6, for a chain ending at $\pi_1$; Definitions 3.4 and 3.5, p. 6)][davidson2012upgma], whose
count of these rays in the proof of Proposition 3.11 (p. 9) runs over $2 \le s \le n$. -/
theorem_wanted isExtreme_ray_upgmaCone_iff {X : Type} [Fintype X] [DecidableEq X]
    {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) (v : X → X → ℝ) :
    (v ≠ 0 ∧ IsExtreme ℝ (upgmaCone π) {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v}) ↔
      ∃ s, 2 ≤ s ∧ s ≤ Fintype.card X ∧ ∃ F, IsTraversal (π s) F ∧
        ∃ t : ℝ, 0 < t ∧ v = t • inducedVector (π s) F

/-- **Number of extreme rays of a UPGMA cone.** For a maximal chain $\pi$ of partitions of a
finite set $X$ of $n$ taxa, $\pi_s$ having $s$ blocks, the UPGMA cone $\mathcal{P}(\pi)$ has
exactly $\sum_{s=2}^{n} \prod_{B \in \pi_s} |B|^{s-1}$ extreme rays, the rays
$\{t v : t \ge 0\}$ with $v \ne 0$ that are extreme subsets of $\mathcal{P}(\pi)$.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (proof of
Proposition 3.11, p. 9)][davidson2012upgma]. -/
theorem_wanted ncard_extremeRays_upgmaCone {X : Type} [Fintype X] [DecidableEq X]
    {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) :
    {R : Set (X → X → ℝ) | ∃ v : X → X → ℝ, v ≠ 0 ∧ R = {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
      IsExtreme ℝ (upgmaCone π) R}.ncard =
      ∑ s ∈ Finset.Icc 2 (Fintype.card X), ∏ B ∈ π s, B.card ^ (s - 1)

/-- **UPGMA cones have exponentially many extreme rays.** There are a real $c > 1$ and an
integer $N$ such that, for every finite set $X$ of $n \ge N$ taxa and every maximal chain $\pi$
of partitions of $X$, the UPGMA cone $\mathcal{P}(\pi)$ has at least $c^n$ extreme rays, the
rays $\{t v : t \ge 0\}$ with $v \ne 0$ that are extreme subsets of $\mathcal{P}(\pi)$.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Theorem 3.1,
p. 4; Proposition 3.11, p. 9)][davidson2012upgma]. -/
theorem_wanted exists_pow_le_ncard_extremeRays_upgmaCone :
    ∃ c : ℝ, 1 < c ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X]
      (π : ℕ → Finset (Finset X)), IsMaximalChain π → N ≤ Fintype.card X →
        c ^ Fintype.card X ≤ ({R : Set (X → X → ℝ) | ∃ v : X → X → ℝ, v ≠ 0 ∧
          R = {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧ IsExtreme ℝ (upgmaCone π) R}.ncard : ℝ)

/-- **Comb chains have the fewest extreme rays.** Let $\pi$ and $\pi'$ be maximal chains of
partitions of a finite set $X$ of taxa, where each partition $\pi'_s$ has at most one block with
more than one taxon. Then the UPGMA cone $\mathcal{P}(\pi')$ has at most as many extreme rays as
$\mathcal{P}(\pi)$, the extreme rays being the rays $\{t v : t \ge 0\}$ with $v \ne 0$ that are
extreme subsets of the cone.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Corollary 4.3,
p. 10)][davidson2012upgma], whose proof there identifies these chains with the comb (caterpillar)
tree topology. -/
theorem_wanted ncard_extremeRays_upgmaCone_le_of_isCombChain {X : Type} [Fintype X]
    [DecidableEq X] {π π' : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    (hπ' : IsMaximalChain π') (hcomb : IsCombChain π') :
    {R : Set (X → X → ℝ) | ∃ v : X → X → ℝ, v ≠ 0 ∧ R = {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
      IsExtreme ℝ (upgmaCone π') R}.ncard ≤
    {R : Set (X → X → ℝ) | ∃ v : X → X → ℝ, v ≠ 0 ∧ R = {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
      IsExtreme ℝ (upgmaCone π) R}.ncard

/-- **UPGMA regions are not convex in general.** On four taxa there is a maximal chain $\pi$ of
partitions whose UPGMA region, the union of the UPGMA cones $\mathcal{P}(\pi')$ over the maximal
chains $\pi'$ whose clusters (the blocks of their partitions) are those of $\pi$, is not convex.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Corollary 4.1,
pp. 9–10)][davidson2012upgma], proved there with the two chains of the tree $((12)(34))$. -/
theorem_wanted exists_not_convex_upgmaRegion :
    ∃ π : ℕ → Finset (Finset (Fin 4)), IsMaximalChain π ∧
      ¬ Convex ℝ (upgmaRegion (chainClusters π))

/-- **Two UPGMA cones that do not meet in a face.** On four taxa there are maximal chains $\pi$
and $\pi'$ of partitions whose UPGMA cones meet in a set that is not a face (an extreme subset)
of $\mathcal{P}(\pi)$.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Corollary 4.2,
p. 10)][davidson2012upgma], where two such chains on four taxa show that the UPGMA cones do not
form a fan. -/
theorem_wanted exists_not_isExtreme_upgmaCone_inter :
    ∃ π π' : ℕ → Finset (Finset (Fin 4)), IsMaximalChain π ∧ IsMaximalChain π' ∧
      ¬ IsExtreme ℝ (upgmaCone π) (upgmaCone π ∩ upgmaCone π')

end Cslib.Bioinformatics.Phylogenetics.UPGMACones
