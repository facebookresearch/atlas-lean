/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Polyhedral structure of UPGMA cones

UPGMA (`UpgmaReaches`, defined in `Splits`) clusters a finite set `X` of `n` taxa by merging, at
each step, two blocks of least average linkage `avgDist d C D`. A run records a *maximal chain*
`π n ⋖ π (n - 1) ⋖ ⋯ ⋖ π 1` of the lattice of partitions of `X`: `π n` is the partition into
singletons and `π i` merges two distinct blocks of `π (i + 1)` (`IsMaximalChain`; `π i` has `i`
blocks, and only `π 1, …, π n` are constrained). The *UPGMA cone* `upgmaCone π` of a chain is the
closure of the set of dissimilarity maps (`IsDissimilarityMap`: symmetric, zero on the diagonal,
nonnegative) on which UPGMA returns the chain (`UpgmaReturns`).

## Main results

* `upgmaCone_polyhedral`: for a maximal chain `π`, `upgmaCone π` is the set of dissimilarity maps
  satisfying the *step inequalities* (`UpgmaStepInequalities`): at each step the two merged blocks
  have average linkage at most that of every pair of distinct blocks. It is a pointed polyhedral
  cone: the dual of a finite set of linear functionals (Mathlib's `PointedCone.DualFG`) that
  contains no line (`ConvexCone.Salient`) (Davidson and Sullivant, Proposition 3.2 and
  Theorem 3.1).
* `upgmaReaches_of_mem_upgmaCone`: on every map of the cone and for each `1 ≤ i ≤ n`, some run of
  UPGMA, breaking ties suitably, reaches `π i`.

The traversals of a partition (`IsTraversal`), their induced vectors (`inducedVector`), comb
chains (`IsCombChain`), the clusters of a chain (`chainClusters`) and the UPGMA region of a tree
(`upgmaRegion`) are defined here for the statements of `WantedExt.Biology.UPGMAConesWanted`: the
`O(n³)` bound on the facets, the extreme rays and their number, and the source's Section 4.

## Implementation notes

* Dissimilarity maps are functions `X → X → ℝ`. Those that are symmetric and vanish on the
  diagonal form a subspace identified with `ℝ^(n choose 2)` through their values on pairs of
  distinct taxa, which is where the source places its cones. `IsDissimilarityMap` is a predicate
  on functions because the cones are sets of functions; it adds symmetry to the two laws of
  `Dissimilarity` (`MathlibExt.Topology.MetricSpace.Dissimilarity`), and it allows the zero values
  off the diagonal that `Cslib.MachineLearning.Clustering.Dissimilarity` excludes.
* A maximal chain is given by its partitions, indexed by their number of blocks, with each step an
  `UpgmaReaches` merge, rather than as a `Flag` of the lattice of partitions or as a sequence of
  `Finpartition.IsPairMerge` covers; the private lemmas on blocks go through Mathlib's
  `Setoid.IsPartition`.
* *Ties.* `UpgmaReturns d π` asks that every run of UPGMA on `d`, whatever the tie-breaking,
  returns `π`. Every run does so where the strict step inequalities hold, and the closure of the
  set of dissimilarity maps on which UPGMA returns `π` is the set cut out by the non-strict ones
  (`upgmaCone_polyhedral`), on which, for each `i`, some run reaches `π i`
  (`upgmaReaches_of_mem_upgmaCone`). The proof approaches each map of the cone along the
  ultrametric that counts the partitions of the chain separating two taxa, on which UPGMA's
  choices are forced.
* *Chains and trees.* A maximal chain is the same as a rooted binary tree whose interior vertices
  are ranked (Davidson and Sullivant, §2). `upgmaRegion H` takes the union of the cones of all
  chains whose clusters are the members of `H`, as the source does for a tree `T` (§3). It is not
  claimed to be convex: the source shows that it is not convex in general (Corollary 4.1).

## References

* [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones*][davidson2012upgma]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.UPGMACones

open Cslib.Bioinformatics.Phylogenetics.Splits

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Maximal chains, dissimilarity maps and UPGMA cones -/

/-- **Maximal chain of set partitions.** For a finite set $X$ of $n$ taxa, a sequence $\pi$ of
families of subsets of $X$ is a maximal chain
$\pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ of the lattice of partitions of $X$
when $\pi_n$ is the partition of $X$ into singletons and, for each $1 \le i < n$, there are two
distinct blocks $A \ne B$ of $\pi_{i+1}$ such that $\pi_i$ consists of $A \cup B$ and of the
blocks of $\pi_{i+1}$ other than $A$ and $B$. Only $\pi_1, \dots, \pi_n$ are constrained.

Source: introduced here, for the maximal chains of the lattice of partitions of [R. Davidson and
S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (§2, p. 2)][davidson2012upgma], in which
each cover joins two blocks. -/
def IsMaximalChain (π : ℕ → Finset (Finset X)) : Prop :=
  π (Fintype.card X) = Finset.univ.image ({·}) ∧
    ∀ i, 1 ≤ i → i < Fintype.card X → ∃ A ∈ π (i + 1), ∃ B ∈ π (i + 1), A ≠ B ∧
      π i = insert (A ∪ B) (((π (i + 1)).erase A).erase B)

/-- **Dissimilarity map.** A function $d : X \times X \to \mathbb{R}$ on a finite set $X$ of taxa
is a dissimilarity map when $d(x, y) = d(y, x)$, $d(x, x) = 0$ and $d(x, y) \ge 0$ for all
$x, y \in X$. Such maps are identified with the vectors of $\mathbb{R}_{\ge 0}^{\binom{n}{2}}$,
$n = |X|$, through their values on pairs of distinct taxa.

Source: introduced here, for the dissimilarity maps $d \in \mathbb{R}_{\ge 0}^{n(n-1)/2}$ of
[R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Algorithm 2.2,
p. 3)][davidson2012upgma]. -/
def IsDissimilarityMap (d : X → X → ℝ) : Prop :=
  (∀ x y, d x y = d y x) ∧ (∀ x, d x x = 0) ∧ ∀ x y, 0 ≤ d x y

/-- **UPGMA returns a maximal chain.** On a function $d : X \times X \to \mathbb{R}$, a run of
UPGMA starts from the partition of the finite set $X$ into singletons and repeatedly merges two
distinct blocks $C, D$ of the current partition whose average linkage
$\bar d(C, D) = \frac{1}{|C|\,|D|} \sum_{x \in C,\, y \in D} d(x, y)$ is least among all ordered
pairs of distinct blocks, ties broken in any way. UPGMA returns a sequence $\pi$ of families of
subsets of $X$ on $d$ when every partition $P$ reached by some run equals $\pi_{|P|}$, the member
of $\pi$ indexed by the number $|P|$ of blocks of $P$.

Source: introduced here, for the UPGMA algorithm of [R. Davidson and S. Sullivant, *Polyhedral
Combinatorics of UPGMA Cones* (Algorithm 2.2 and Eq. (1), p. 3)][davidson2012upgma]. -/
def UpgmaReturns (d : X → X → ℝ) (π : ℕ → Finset (Finset X)) : Prop :=
  ∀ P c, UpgmaReaches d P c → P = π P.card

/-- **UPGMA cone.** The UPGMA cone $\mathcal{P}(\pi)$ of a sequence $\pi$ of families of subsets
of a finite set $X$ is the closure, in the space $\mathbb{R}^{X \times X}$ of functions
$X \times X \to \mathbb{R}$, of the set of dissimilarity maps on which UPGMA returns $\pi$, ties
broken in any way.

Source: introduced here, for the UPGMA cone $\mathcal{P}(C)$ of [R. Davidson and S. Sullivant,
*Polyhedral Combinatorics of UPGMA Cones* (§3, p. 4)][davidson2012upgma], which is defined there
for a maximal chain $C$ of partitions, as a subset of $\mathbb{R}_{\ge 0}^{n(n-1)/2}$, without a
rule for ties. -/
def upgmaCone (π : ℕ → Finset (Finset X)) : Set (X → X → ℝ) :=
  closure {d | IsDissimilarityMap d ∧ UpgmaReturns d π}

/-- **UPGMA step inequalities.** A function $d : X \times X \to \mathbb{R}$ satisfies the step
inequalities of a sequence $\pi$ of families of subsets of a set $X$ of $n$ taxa when, for every
$1 \le i < n$, all distinct $A, B \in \pi_{i+1}$ with $A \cup B \in \pi_i$ and all distinct
$E, F \in \pi_{i+1}$, the average linkages satisfy $\bar d(A, B) \le \bar d(E, F)$, where
$\bar d(C, D) = \frac{1}{|C|\,|D|} \sum_{x \in C,\, y \in D} d(x, y)$.

Source: introduced here, for the inequalities between average linkages of [R. Davidson and
S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Proposition 3.2, p. 5)][davidson2012upgma],
which are stated there for a partial chain $\pi_s \lessdot \cdots \lessdot \pi_t$ of partitions, in
the distances between the blocks of $\pi_s$, and for the pairs of blocks other than the merged
pair. -/
def UpgmaStepInequalities (d : X → X → ℝ) (π : ℕ → Finset (Finset X)) : Prop :=
  ∀ i, 1 ≤ i → i < Fintype.card X → ∀ A ∈ π (i + 1), ∀ B ∈ π (i + 1), A ≠ B → A ∪ B ∈ π i →
    ∀ E ∈ π (i + 1), ∀ F ∈ π (i + 1), E ≠ F → avgDist d A B ≤ avgDist d E F

/-! ### Blocks along a maximal chain -/

-- The blocks of `P`, seen as sets, form a partition of the taxa (Mathlib's
-- `Setoid.IsPartition`): no block is empty and every taxon lies in exactly one block.
private def IsBlocks (P : Finset (Finset X)) : Prop :=
  Setoid.IsPartition ((↑) '' (P : Set (Finset X)) : Set (Set X))

omit [Fintype X] [DecidableEq X] in
private theorem isBlocks_iff {P : Finset (Finset X)} :
    IsBlocks P ↔ ∅ ∉ P ∧ ∀ x, ∃! B, B ∈ P ∧ x ∈ B := by
  unfold IsBlocks Setoid.IsPartition
  refine and_congr (by simp) (forall_congr' fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨B, hB, rfl⟩, hxB⟩, huniq⟩
    exact ⟨B, ⟨hB, hxB⟩, fun B' hB' =>
      Finset.coe_injective (huniq _ ⟨⟨B', hB'.1, rfl⟩, Finset.mem_coe.mpr hB'.2⟩)⟩
  · rintro ⟨B, ⟨hB, hxB⟩, huniq⟩
    refine ⟨B, ⟨⟨B, hB, rfl⟩, Finset.mem_coe.mpr hxB⟩, ?_⟩
    rintro _ ⟨⟨B', hB', rfl⟩, hxB'⟩
    rw [huniq B' ⟨hB', hxB'⟩]

private theorem isBlocks_singletons : IsBlocks (Finset.univ.image ({·} : X → Finset X)) := by
  refine isBlocks_iff.mpr ⟨fun h => ?_, fun x => ⟨{x}, ⟨Finset.mem_image_of_mem _
    (Finset.mem_univ x), Finset.mem_singleton_self x⟩, ?_⟩⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
    exact Finset.singleton_ne_empty y hy
  · rintro B ⟨hB, hxB⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_singleton.mp hxB]

omit [Fintype X] [DecidableEq X] in
private theorem IsBlocks.eq_of_mem {P : Finset (Finset X)} (hP : IsBlocks P) {B B' : Finset X}
    (hB : B ∈ P) (hB' : B' ∈ P) {x : X} (hx : x ∈ B) (hx' : x ∈ B') : B = B' :=
  Finset.coe_injective (Setoid.eq_of_mem_eqv_class hP.2 ⟨B, hB, rfl⟩ (Finset.mem_coe.mpr hx)
    ⟨B', hB', rfl⟩ (Finset.mem_coe.mpr hx'))

omit [Fintype X] [DecidableEq X] in
private theorem IsBlocks.nonempty {P : Finset (Finset X)} (hP : IsBlocks P) {B : Finset X}
    (hB : B ∈ P) : B.Nonempty :=
  Finset.coe_nonempty.mp (Setoid.nonempty_of_mem_partition hP ⟨B, hB, rfl⟩)

omit [Fintype X] [DecidableEq X] in
private theorem IsBlocks.exists_mem {P : Finset (Finset X)} (hP : IsBlocks P) (x : X) :
    ∃ B ∈ P, x ∈ B :=
  ((isBlocks_iff.mp hP).2 x).exists

omit [Fintype X] in
private theorem mem_of_mem_erase_erase {P : Finset (Finset X)} {A B C : Finset X}
    (h : C ∈ (P.erase A).erase B) : C ∈ P :=
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)

omit [Fintype X] in
private theorem IsBlocks.merge {P : Finset (Finset X)} (hP : IsBlocks P) {A B : Finset X}
    (hA : A ∈ P) (hB : B ∈ P) : IsBlocks (insert (A ∪ B) ((P.erase A).erase B)) := by
  refine isBlocks_iff.mpr ⟨fun h => ?_, fun x => ?_⟩
  · rcases Finset.mem_insert.mp h with h | h
    · exact (hP.nonempty hA).ne_empty (Finset.union_eq_empty.mp h.symm).1
    · exact (isBlocks_iff.mp hP).1 (mem_of_mem_erase_erase h)
  · obtain ⟨C, ⟨hC, hxC⟩, huniq⟩ := (isBlocks_iff.mp hP).2 x
    by_cases hCAB : C = A ∨ C = B
    · refine ⟨A ∪ B, ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · rcases hCAB with rfl | rfl
        · exact Finset.mem_union_left _ hxC
        · exact Finset.mem_union_right _ hxC
      · rintro D ⟨hD, hxD⟩
        rcases Finset.mem_insert.mp hD with hD | hD
        · exact hD
        · have hDC := huniq D ⟨mem_of_mem_erase_erase hD, hxD⟩
          rcases hCAB with rfl | rfl
          · exact absurd hDC (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hD))
          · exact absurd hDC (Finset.ne_of_mem_erase hD)
    · have hCAB : C ≠ A ∧ C ≠ B := not_or.mp hCAB
      refine ⟨C, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCAB.2,
        Finset.mem_erase.mpr ⟨hCAB.1, hC⟩⟩), hxC⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      rcases Finset.mem_insert.mp hD with rfl | hD
      · rcases Finset.mem_union.mp hxD with h | h
        · exact absurd (huniq A ⟨hA, h⟩).symm hCAB.1
        · exact absurd (huniq B ⟨hB, h⟩).symm hCAB.2
      · exact huniq D ⟨mem_of_mem_erase_erase hD, hxD⟩

omit [Fintype X] in
private theorem IsBlocks.card_merge {P : Finset (Finset X)} (hP : IsBlocks P) {A B : Finset X}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    (insert (A ∪ B) ((P.erase A).erase B)).card + 1 = P.card := by
  -- The count follows the `hcard` step in the proof of `exists_upgmaReaches_univ` in `Splits`.
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    obtain ⟨x, hx⟩ := hP.nonempty hA
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
      (hP.eq_of_mem (mem_of_mem_erase_erase h) hA (Finset.mem_union_left _ hx) hx)
  have h2 : 1 < P.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hAB, hB⟩),
    Finset.card_erase_of_mem hA]
  omega

omit [Fintype X] in
/-- In a family of blocks, the union of two distinct blocks is a block of the family obtained by
merging `A` and `B` exactly when the two blocks are `A` and `B`. -/
private theorem IsBlocks.union_mem_merge_iff {P : Finset (Finset X)} (hP : IsBlocks P)
    {A B E F : Finset X} (hA : A ∈ P) (hB : B ∈ P) (hE : E ∈ P) (hF : F ∈ P) (hEF : E ≠ F) :
    E ∪ F ∈ insert (A ∪ B) ((P.erase A).erase B) ↔ (E = A ∧ F = B) ∨ (E = B ∧ F = A) := by
  obtain ⟨x, hx⟩ := hP.nonempty hE
  obtain ⟨y, hy⟩ := hP.nonempty hF
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · have hxAB : x ∈ A ∪ B := h ▸ Finset.mem_union_left _ hx
      have hyAB : y ∈ A ∪ B := h ▸ Finset.mem_union_right _ hy
      have hE' : E = A ∨ E = B := (Finset.mem_union.mp hxAB).imp
        (fun h' => hP.eq_of_mem hE hA hx h') (fun h' => hP.eq_of_mem hE hB hx h')
      have hF' : F = A ∨ F = B := (Finset.mem_union.mp hyAB).imp
        (fun h' => hP.eq_of_mem hF hA hy h') (fun h' => hP.eq_of_mem hF hB hy h')
      rcases hE' with rfl | rfl <;> rcases hF' with rfl | rfl
      · exact absurd rfl hEF
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hEF
    · have hG := mem_of_mem_erase_erase h
      exact absurd ((hP.eq_of_mem hG hE (Finset.mem_union_left _ hx) hx).symm.trans
        (hP.eq_of_mem hG hF (Finset.mem_union_right _ hy) hy)) hEF
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Finset.mem_insert_self _ _
    · rw [Finset.union_comm]
      exact Finset.mem_insert_self _ _

omit [Fintype X] in
private theorem merge_comm (P : Finset (Finset X)) (A B : Finset X) :
    insert (B ∪ A) ((P.erase B).erase A) = insert (A ∪ B) ((P.erase A).erase B) := by
  rw [Finset.union_comm, Finset.erase_right_comm]

/-- Along a maximal chain, `π i` (for `1 ≤ i ≤ n`) is a family of blocks with `i` members. -/
private theorem IsMaximalChain.isBlocks_card {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card X) :
    IsBlocks (π i) ∧ (π i).card = i := by
  have key : ∀ k, k < Fintype.card X →
      IsBlocks (π (Fintype.card X - k)) ∧ (π (Fintype.card X - k)).card = Fintype.card X - k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hπ.1]
      exact ⟨isBlocks_singletons, by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hb, hc⟩ := ih (by omega)
      have hi' : Fintype.card X - (k + 1) + 1 = Fintype.card X - k := by omega
      obtain ⟨A, hA, B, hB, hAB, heq⟩ := hπ.2 (Fintype.card X - (k + 1)) (by omega) (by omega)
      rw [hi'] at hA hB heq
      rw [heq]
      exact ⟨hb.merge hA hB, by have := hb.card_merge hA hB hAB; omega⟩
  have := key (Fintype.card X - i) (by omega)
  rwa [Nat.sub_sub_self hin] at this

/-- Along a maximal chain, every block of `π j` lies inside a block of `π i` when
`1 ≤ i ≤ j ≤ n`. -/
private theorem IsMaximalChain.exists_superset {π : ℕ → Finset (Finset X)}
    (hπ : IsMaximalChain π) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ Fintype.card X)
    {C : Finset X} (hC : C ∈ π j) : ∃ D ∈ π i, C ⊆ D := by
  induction j, hij using Nat.le_induction generalizing C with
  | base => exact ⟨C, hC, subset_rfl⟩
  | succ j hij ih =>
    obtain ⟨A, hA, B, hB, hAB, heq⟩ := hπ.2 j (by omega) (by omega)
    have hstep : ∃ D ∈ π j, C ⊆ D := by
      rw [heq]
      by_cases hCA : C = A
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hCA ▸ Finset.subset_union_left⟩
      by_cases hCB : C = B
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hCB ▸ Finset.subset_union_right⟩
      exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCB,
        Finset.mem_erase.mpr ⟨hCA, hC⟩⟩), subset_rfl⟩
    obtain ⟨D, hD, hCD⟩ := hstep
    obtain ⟨D', hD', hDD'⟩ := ih (by omega) hD
    exact ⟨D', hD', hCD.trans hDD'⟩

/-- Along a maximal chain, the block of `π i` containing a taxon of a block `E` of `π (i + 1)`
is the merged block if `E` is one of the two merged blocks, and `E` itself otherwise. -/
private theorem IsMaximalChain.block_eq {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < Fintype.card X) {A B : Finset X} (hA : A ∈ π (i + 1))
    (hB : B ∈ π (i + 1)) (heq : π i = insert (A ∪ B) (((π (i + 1)).erase A).erase B))
    {E G : Finset X} (hE : E ∈ π (i + 1)) (hG : G ∈ π i) {x : X} (hxE : x ∈ E) (hxG : x ∈ G) :
    (G = A ∪ B ∧ (E = A ∨ E = B)) ∨ G = E := by
  have hb := (hπ.isBlocks_card (i := i + 1) (by omega) (by omega)).1
  rw [heq] at hG
  rcases Finset.mem_insert.mp hG with rfl | hG
  · refine Or.inl ⟨rfl, ?_⟩
    rcases Finset.mem_union.mp hxG with h | h
    · exact Or.inl (hb.eq_of_mem hE hA hxE h)
    · exact Or.inr (hb.eq_of_mem hE hB hxE h)
  · exact Or.inr (hb.eq_of_mem (mem_of_mem_erase_erase hG) hE hxG hxE)

/-! ### The average linkage -/

omit [Fintype X] [DecidableEq X] in
private theorem avgDist_comm_of_symm {d : X → X → ℝ} (hd : ∀ x y, d x y = d y x)
    (A B : Finset X) : avgDist d A B = avgDist d B A := by
  unfold avgDist
  rw [Finset.sum_comm, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hd x y

omit [Fintype X] [DecidableEq X] in
private theorem avgDist_add_smul (d d' : X → X → ℝ) (t : ℝ) (A B : Finset X) :
    avgDist (d + t • d') A B = avgDist d A B + t * avgDist d' A B := by
  unfold avgDist
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_div, mul_div_assoc]

omit [Fintype X] [DecidableEq X] in
private theorem avgDist_eq_of_forall {d : X → X → ℝ} {A B : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) {c : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, d x y = c) : avgDist d A B = c := by
  unfold avgDist
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h x hx y hy]
  have hA' : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hB' : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype X] [DecidableEq X] in
private theorem le_avgDist_of_forall {d : X → X → ℝ} {A B : Finset X} (hA : A.Nonempty)
    (hB : B.Nonempty) {c : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, c ≤ d x y) : c ≤ avgDist d A B := by
  unfold avgDist
  have hpos : (0 : ℝ) < A.card * B.card := by
    have := hA.card_pos; have := hB.card_pos; positivity
  rw [le_div_iff₀ hpos]
  calc c * (A.card * B.card) = ∑ x ∈ A, ∑ y ∈ B, c := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, d x y :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h x hx y hy

/-! ### Where UPGMA's choices are forced -/

-- The strict step inequalities: at every step the merged pair has strictly smaller average
-- linkage than every other pair of blocks.
private def StrictSteps (d : X → X → ℝ) (π : ℕ → Finset (Finset X)) : Prop :=
  ∀ i, 1 ≤ i → i < Fintype.card X → ∀ A ∈ π (i + 1), ∀ B ∈ π (i + 1), A ≠ B → A ∪ B ∈ π i →
    ∀ E ∈ π (i + 1), ∀ F ∈ π (i + 1), E ≠ F → E ∪ F ∉ π i → avgDist d A B < avgDist d E F

private theorem card_image_singleton :
    (Finset.univ.image ({·} : X → Finset X)).card = Fintype.card X := by
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- Under the strict step inequalities, every run of UPGMA follows the chain. -/
private theorem upgmaReturns_of_strictSteps {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {d : X → X → ℝ} (hs : StrictSteps d π) : UpgmaReturns d π := by
  intro P c h
  suffices P.card ≤ Fintype.card X ∧ P = π P.card from this.2
  induction h with
  | init => rw [card_image_singleton]; exact ⟨le_rfl, hπ.1.symm⟩
  | @step P c C D hreach hC hD hCD hmin ih =>
    obtain ⟨hcard, hP⟩ := ih
    have h2 : 1 < P.card := Finset.one_lt_card.mpr ⟨C, hC, D, hD, hCD⟩
    obtain ⟨A, hA', B, hB', hAB, heq⟩ := hπ.2 (P.card - 1) (by omega) (by omega)
    have hPi : π (P.card - 1 + 1) = P := by rw [Nat.sub_add_cancel (by omega)]; exact hP.symm
    have hA : A ∈ P := hPi ▸ hA'
    have hB : B ∈ P := hPi ▸ hB'
    have hC' : C ∈ π (P.card - 1 + 1) := hPi.symm ▸ hC
    have hD' : D ∈ π (P.card - 1 + 1) := hPi.symm ▸ hD
    have hABi : A ∪ B ∈ π (P.card - 1) := heq ▸ Finset.mem_insert_self _ _
    rw [hPi] at heq
    have hb := (hπ.isBlocks_card (i := P.card) (by omega) hcard).1
    rw [← hP] at hb
    have hCD' : C ∪ D ∈ π (P.card - 1) := by
      by_contra hno
      have hlt := hs (P.card - 1) (by omega) (by omega) A hA' B hB' hAB hABi C hC' D hD' hCD hno
      linarith [hmin A hA B hB hAB]
    have hci := (hπ.isBlocks_card (i := P.card - 1) (by omega) (by omega)).2
    rw [heq] at hCD' hci
    rcases (hb.union_mem_merge_iff hA hB hC hD hCD).mp hCD' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hci]; exact ⟨by omega, heq.symm⟩
    · rw [merge_comm, hci]; exact ⟨by omega, heq.symm⟩

/-- If UPGMA returns the chain, every partition of the chain is reached by some run. -/
private theorem reaches_of_upgmaReturns {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {d : X → X → ℝ} (hR : UpgmaReturns d π) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card X) :
    ∃ c, UpgmaReaches d (π i) c := by
  have key : ∀ k, k < Fintype.card X → ∃ c, UpgmaReaches d (π (Fintype.card X - k)) c := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, hπ.1]; exact ⟨_, UpgmaReaches.init⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨hb, hcard⟩ := hπ.isBlocks_card (i := Fintype.card X - k) (by omega) (by omega)
      -- The least-average-linkage step follows the proof of `exists_upgmaReaches_univ` in `Splits`.
      have hne : (π (Fintype.card X - k)).offDiag.Nonempty := by
        obtain ⟨E, hE, F, hF, hEF⟩ :=
          Finset.one_lt_card.mp (show 1 < (π (Fintype.card X - k)).card by omega)
        exact ⟨(E, F), Finset.mem_offDiag.mpr ⟨hE, hF, hEF⟩⟩
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p => avgDist d p.1 p.2) hne
      obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
      have hstep := UpgmaReaches.step hc hp1 hp2 hp12 fun E hE F hF hEF =>
        hmin (E, F) (Finset.mem_offDiag.mpr ⟨hE, hF, hEF⟩)
      have hret := hR _ _ hstep
      have hcm := hb.card_merge hp1 hp2 hp12
      rw [show (insert (p.1 ∪ p.2) (((π (Fintype.card X - k)).erase p.1).erase p.2)).card =
        Fintype.card X - (k + 1) by omega] at hret
      exact ⟨_, hret ▸ hstep⟩
  have := key (Fintype.card X - i) (by omega)
  rwa [Nat.sub_sub_self hin] at this

/-- If UPGMA returns the chain, each pair of least average linkage at a step is merged there. -/
private theorem union_mem_of_upgmaReturns {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {d : X → X → ℝ} (hR : UpgmaReturns d π) {i : ℕ} (hi : 1 ≤ i) (hin : i < Fintype.card X)
    {E F : Finset X} (hE : E ∈ π (i + 1)) (hF : F ∈ π (i + 1)) (hEF : E ≠ F)
    (hmin : ∀ E' ∈ π (i + 1), ∀ F' ∈ π (i + 1), E' ≠ F' → avgDist d E F ≤ avgDist d E' F') :
    E ∪ F ∈ π i := by
  obtain ⟨c, hc⟩ := reaches_of_upgmaReturns hπ hR (i := i + 1) (by omega) (by omega)
  obtain ⟨hb, hcard⟩ := hπ.isBlocks_card (i := i + 1) (by omega) (by omega)
  have hstep := UpgmaReaches.step hc hE hF hEF hmin
  have hret := hR _ _ hstep
  have hcm := hb.card_merge hE hF hEF
  rw [show (insert (E ∪ F) (((π (i + 1)).erase E).erase F)).card = i by omega] at hret
  rw [← hret]
  exact Finset.mem_insert_self _ _

/-- If UPGMA returns the chain on a symmetric `d`, then `d` satisfies the step inequalities. -/
private theorem upgmaStepInequalities_of_upgmaReturns {π : ℕ → Finset (Finset X)}
    (hπ : IsMaximalChain π) {d : X → X → ℝ} (hd : ∀ x y, d x y = d y x)
    (hR : UpgmaReturns d π) : UpgmaStepInequalities d π := by
  intro i hi hin A hA B hB hAB hABi E hE F hF hEF
  obtain ⟨hb, hcard⟩ := hπ.isBlocks_card (i := i + 1) (by omega) (by omega)
  -- The least-average-linkage step follows the proof of `exists_upgmaReaches_univ` in `Splits`.
  have hne : (π (i + 1)).offDiag.Nonempty := ⟨(A, B), Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p => avgDist d p.1 p.2) hne
  obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
  have hmin' : ∀ E' ∈ π (i + 1), ∀ F' ∈ π (i + 1), E' ≠ F' → avgDist d p.1 p.2 ≤ avgDist d E' F' :=
    fun E' hE' F' hF' hEF' => hmin (E', F') (Finset.mem_offDiag.mpr ⟨hE', hF', hEF'⟩)
  have hpi := union_mem_of_upgmaReturns hπ hR hi hin hp1 hp2 hp12 hmin'
  obtain ⟨A₀, hA₀, B₀, hB₀, -, heq⟩ := hπ.2 i hi hin
  rw [heq] at hABi hpi
  have h1 := (hb.union_mem_merge_iff hA₀ hB₀ hA hB hAB).mp hABi
  have h2 := (hb.union_mem_merge_iff hA₀ hB₀ hp1 hp2 hp12).mp hpi
  have hval : avgDist d A B = avgDist d p.1 p.2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h3, h4] <;> exact avgDist_comm_of_symm hd _ _
  rw [hval]
  exact hmin' E hE F hF hEF

/-! ### A dissimilarity map on which UPGMA's choices are forced -/

-- The number of partitions `π j` (`1 ≤ j ≤ n`) in which `x` and `y` lie in different blocks:
-- an ultrametric that grows by one at each step, so that UPGMA must follow the chain.
private noncomputable def chainDepth (π : ℕ → Finset (Finset X)) (x y : X) : ℝ :=
  ((Finset.Icc 1 (Fintype.card X)).filter fun j => ∀ B ∈ π j, x ∈ B → y ∉ B).card

private theorem chainDepth_symm (π : ℕ → Finset (Finset X)) (x y : X) :
    chainDepth π x y = chainDepth π y x := by
  unfold chainDepth
  congr 2
  exact Finset.filter_congr fun j _ =>
    ⟨fun h B hB hy hx => h B hB hx hy, fun h B hB hx hy => h B hB hy hx⟩

private theorem isDissimilarityMap_chainDepth {π : ℕ → Finset (Finset X)}
    (hπ : IsMaximalChain π) : IsDissimilarityMap (chainDepth π) := by
  refine ⟨chainDepth_symm π, fun x => ?_, fun _ _ => Nat.cast_nonneg _⟩
  unfold chainDepth
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj h
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  obtain ⟨B, hB, hxB⟩ := (hπ.isBlocks_card hj1 hjn).1.exists_mem x
  exact h B hB hxB hxB

/-- Taxa in two distinct blocks of `π (i + 1)` lie in different blocks of every finer `π j`. -/
private theorem IsMaximalChain.separated {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) (hjn : j ≤ Fintype.card X) {E F : Finset X}
    (hE : E ∈ π (i + 1)) (hF : F ∈ π (i + 1)) (hEF : E ≠ F) {x y : X} (hx : x ∈ E)
    (hy : y ∈ F) : ∀ G ∈ π j, x ∈ G → y ∉ G := by
  intro G hG hxG hyG
  obtain ⟨D, hD, hGD⟩ := hπ.exists_superset (by omega) hij hjn hG
  have hb := (hπ.isBlocks_card (i := i + 1) (by omega) (by omega)).1
  exact hEF ((hb.eq_of_mem hE hD hx (hGD hxG)).trans (hb.eq_of_mem hD hF (hGD hyG) hy))

private theorem chainDepth_merged {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) {i : ℕ}
    (hi : 1 ≤ i) (hin : i < Fintype.card X) {A B : Finset X} (hA : A ∈ π (i + 1))
    (hB : B ∈ π (i + 1)) (hAB : A ≠ B) (hABi : A ∪ B ∈ π i) {x y : X} (hx : x ∈ A)
    (hy : y ∈ B) : chainDepth π x y = ((Fintype.card X - i : ℕ) : ℝ) := by
  unfold chainDepth
  congr 1
  have : ((Finset.Icc 1 (Fintype.card X)).filter fun j => ∀ G ∈ π j, x ∈ G → y ∉ G) =
      Finset.Icc (i + 1) (Fintype.card X) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hjn⟩, hsep⟩
      refine ⟨?_, hjn⟩
      by_contra hji
      obtain ⟨D, hD, hABD⟩ := hπ.exists_superset hj1 (show j ≤ i by omega) hin.le hABi
      exact hsep D hD (hABD (Finset.mem_union_left _ hx)) (hABD (Finset.mem_union_right _ hy))
    · rintro ⟨hj1, hjn⟩
      exact ⟨⟨by omega, hjn⟩, hπ.separated hi hj1 hjn hA hB hAB hx hy⟩
  rw [this, Nat.card_Icc]
  omega

private theorem chainDepth_other {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) {i : ℕ}
    (hi : 1 ≤ i) (hin : i < Fintype.card X) {E F : Finset X} (hE : E ∈ π (i + 1))
    (hF : F ∈ π (i + 1)) (hEF : E ≠ F) (hEFi : E ∪ F ∉ π i) {x y : X} (hx : x ∈ E)
    (hy : y ∈ F) : ((Fintype.card X - i + 1 : ℕ) : ℝ) ≤ chainDepth π x y := by
  unfold chainDepth
  rw [Nat.cast_le]
  have hsub : Finset.Icc i (Fintype.card X) ⊆
      (Finset.Icc 1 (Fintype.card X)).filter fun j => ∀ G ∈ π j, x ∈ G → y ∉ G := by
    intro j hj
    obtain ⟨hij, hjn⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjn⟩, ?_⟩
    rcases Nat.lt_or_ge i j with hlt | hle
    · exact hπ.separated hi hlt hjn hE hF hEF hx hy
    · have hj : j = i := le_antisymm hle hij
      subst hj
      intro G hG hxG hyG
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀, heq⟩ := hπ.2 j hi hin
      have hb := (hπ.isBlocks_card (i := j + 1) (by omega) (by omega)).1
      rcases hπ.block_eq hi hin hA₀ hB₀ heq hE hG hx hxG with ⟨hG1, hE1⟩ | hGE <;>
        rcases hπ.block_eq hi hin hA₀ hB₀ heq hF hG hy hyG with ⟨-, hF1⟩ | hGF
      · apply hEFi
        rw [heq]
        rcases hE1 with rfl | rfl <;> rcases hF1 with rfl | rfl
        · exact absurd rfl hEF
        · exact Finset.mem_insert_self _ _
        · rw [Finset.union_comm]; exact Finset.mem_insert_self _ _
        · exact absurd rfl hEF
      · -- `F = A₀ ∪ B₀` would contain both merged blocks
        obtain ⟨a, ha⟩ := hb.nonempty hA₀
        obtain ⟨b, hb'⟩ := hb.nonempty hB₀
        have hFA : A₀ = F := hb.eq_of_mem hA₀ hF ha (hGF ▸ hG1 ▸ Finset.mem_union_left _ ha)
        have hFB : B₀ = F := hb.eq_of_mem hB₀ hF hb' (hGF ▸ hG1 ▸ Finset.mem_union_right _ hb')
        exact hAB₀ (hFA.trans hFB.symm)
      · obtain ⟨a, ha⟩ := hb.nonempty hA₀
        obtain ⟨b, hb'⟩ := hb.nonempty hB₀
        rcases hπ.block_eq hi hin hA₀ hB₀ heq hF hG hy hyG with ⟨hG2, -⟩ | hGF'
        · have hEA : A₀ = E := hb.eq_of_mem hA₀ hE ha (hGE ▸ hG2 ▸ Finset.mem_union_left _ ha)
          have hEB : B₀ = E := hb.eq_of_mem hB₀ hE hb' (hGE ▸ hG2 ▸ Finset.mem_union_right _ hb')
          exact hAB₀ (hEA.trans hEB.symm)
        · exact hEF (hGE.symm.trans hGF')
      · exact hEF (hGE.symm.trans hGF)
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private theorem strictSteps_chainDepth {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) :
    StrictSteps (chainDepth π) π := by
  intro i hi hin A hA B hB hAB hABi E hE F hF hEF hEFi
  have hb := (hπ.isBlocks_card (i := i + 1) (by omega) (by omega)).1
  have h1 : avgDist (chainDepth π) A B = ((Fintype.card X - i : ℕ) : ℝ) :=
    avgDist_eq_of_forall (hb.nonempty hA) (hb.nonempty hB) fun x hx y hy =>
      chainDepth_merged hπ hi hin hA hB hAB hABi hx hy
  have h2 : ((Fintype.card X - i + 1 : ℕ) : ℝ) ≤ avgDist (chainDepth π) E F :=
    le_avgDist_of_forall (hb.nonempty hE) (hb.nonempty hF) fun x hx y hy =>
      chainDepth_other hπ hi hin hE hF hEF hEFi hx hy
  rw [h1]
  push_cast at h2
  linarith

/-! ### The cone is closed and polyhedral -/

omit [Fintype X] [DecidableEq X] in
private theorem continuous_avgDist (A B : Finset X) :
    Continuous fun d : X → X → ℝ => avgDist d A B := by
  unfold avgDist
  fun_prop

private theorem isClosed_setOf_stepInequalities (π : ℕ → Finset (Finset X)) :
    IsClosed {d : X → X → ℝ | IsDissimilarityMap d ∧ UpgmaStepInequalities d π} := by
  have hc : ∀ x y : X, Continuous fun d : X → X → ℝ => d x y := fun x y =>
    (continuous_apply y).comp (continuous_apply x)
  simp only [IsDissimilarityMap, UpgmaStepInequalities, Set.ofPred_and, Set.ofPred_forall]
  repeat' first
    | exact isClosed_le (continuous_avgDist _ _) (continuous_avgDist _ _)
    | exact isClosed_le continuous_const (hc _ _)
    | exact isClosed_eq (hc _ _) (hc _ _)
    | exact isClosed_eq (hc _ _) continuous_const
    | apply IsClosed.inter
    | (apply isClosed_iInter; intro)

/-- The closure description of the cone: the step inequalities. -/
private theorem upgmaCone_eq_setOf {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) :
    upgmaCone π = {d | IsDissimilarityMap d ∧ UpgmaStepInequalities d π} := by
  refine Set.Subset.antisymm (closure_minimal (fun d hd =>
    ⟨hd.1, upgmaStepInequalities_of_upgmaReturns hπ hd.1.1 hd.2⟩)
    (isClosed_setOf_stepInequalities π)) ?_
  rintro d ⟨hd, hS⟩
  have hmem : ∀ ε : ℝ, ε ∈ Set.Ioi 0 →
      d + ε • chainDepth π ∈ {d | IsDissimilarityMap d ∧ UpgmaReturns d π} := by
    intro ε hε
    rw [Set.mem_Ioi] at hε
    obtain ⟨hsym, hdiag, hnn⟩ := hd
    obtain ⟨hsym0, hdiag0, hnn0⟩ := isDissimilarityMap_chainDepth hπ
    refine ⟨⟨fun x y => ?_, fun x => ?_, fun x y => ?_⟩, upgmaReturns_of_strictSteps hπ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsym x y, hsym0 x y]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdiag x, hdiag0 x, mul_zero,
        add_zero]
    · have := hnn x y
      have := hnn0 x y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · intro i hi hin A hA B hB hAB hABi E hE F hF hEF hEFi
      have h0 := strictSteps_chainDepth hπ i hi hin A hA B hB hAB hABi E hE F hF hEF hEFi
      have h1 := hS i hi hin A hA B hB hAB hABi E hE F hF hEF
      rw [avgDist_add_smul, avgDist_add_smul]
      have := mul_lt_mul_of_pos_left h0 hε
      linarith
  have hcont : Continuous fun ε : ℝ => d + ε • chainDepth π := by fun_prop
  have htend := hcont.tendsto 0
  rw [zero_smul, add_zero] at htend
  exact mem_closure_of_tendsto (htend.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hmem)

-- The linear functional `d ↦ avgDist d A B`.
private noncomputable def avgDistL (A B : Finset X) : Module.Dual ℝ (X → X → ℝ) where
  toFun d := avgDist d A B
  map_add' d d' := by
    unfold avgDist
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' t d := by
    unfold avgDist
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]

-- The linear functional `d ↦ d x y`.
private def evalL (x y : X) : Module.Dual ℝ (X → X → ℝ) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : X => X → ℝ) x)

-- Finitely many linear functionals whose nonnegativity cuts out the cone.
private def coneFunctionals (π : ℕ → Finset (Finset X)) : Set (Module.Dual ℝ (X → X → ℝ)) :=
  {f | (∃ x y, f = evalL x y - evalL y x) ∨ (∃ x, f = -evalL x x) ∨ (∃ x y, f = evalL x y) ∨
    ∃ i, 1 ≤ i ∧ i < Fintype.card X ∧ ∃ A ∈ π (i + 1), ∃ B ∈ π (i + 1), A ≠ B ∧ A ∪ B ∈ π i ∧
      ∃ E ∈ π (i + 1), ∃ F ∈ π (i + 1), E ≠ F ∧ f = avgDistL E F - avgDistL A B}

private theorem finite_coneFunctionals (π : ℕ → Finset (Finset X)) :
    (coneFunctionals π).Finite := by
  have h : coneFunctionals π ⊆
      Set.range (fun p : X × X => evalL p.1 p.2 - evalL p.2 p.1) ∪
        Set.range (fun x : X => -evalL x x) ∪ Set.range (fun p : X × X => evalL p.1 p.2) ∪
        Set.range (fun q : Finset X × Finset X × Finset X × Finset X =>
          avgDistL q.2.2.1 q.2.2.2 - avgDistL q.1 q.2.1) := by
    rintro f (⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ |
      ⟨i, -, -, A, -, B, -, -, -, E, -, F, -, -, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(x, y), rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))
    · exact Or.inl (Or.inr ⟨(x, y), rfl⟩)
    · exact Or.inr ⟨(A, B, E, F), rfl⟩
  exact ((((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).subset h

private theorem mem_dual_coneFunctionals_iff (π : ℕ → Finset (Finset X)) (d : X → X → ℝ) :
    d ∈ PointedCone.dual LinearMap.id (coneFunctionals π) ↔
      IsDissimilarityMap d ∧ UpgmaStepInequalities d π := by
  have hev : ∀ x y, (evalL x y : Module.Dual ℝ (X → X → ℝ)) d = d x y := fun _ _ => rfl
  rw [PointedCone.mem_dual]
  constructor
  · intro h
    have hsym : ∀ x y, d x y = d y x := by
      intro x y
      have h1 := h (Or.inl ⟨x, y, rfl⟩)
      have h2 := h (Or.inl ⟨y, x, rfl⟩)
      simp only [LinearMap.id_apply, LinearMap.sub_apply, hev, sub_nonneg] at h1 h2
      exact le_antisymm h2 h1
    have hnn : ∀ x y, 0 ≤ d x y := fun x y => by
      simpa [hev] using h (Or.inr (Or.inr (Or.inl ⟨x, y, rfl⟩)))
    have hdiag : ∀ x, d x x = 0 := fun x => by
      have := h (Or.inr (Or.inl ⟨x, rfl⟩))
      simp only [LinearMap.id_apply, LinearMap.neg_apply, hev, neg_nonneg] at this
      exact le_antisymm this (hnn x x)
    refine ⟨⟨hsym, hdiag, hnn⟩, fun i hi hin A hA B hB hAB hABi E hE F hF hEF => ?_⟩
    simpa [avgDistL, sub_nonneg] using
      h (Or.inr (Or.inr (Or.inr ⟨i, hi, hin, A, hA, B, hB, hAB, hABi, E, hE, F, hF, hEF, rfl⟩)))
  · rintro ⟨⟨hsym, hdiag, hnn⟩, hS⟩ f hf
    rcases hf with ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, rfl⟩ |
      ⟨i, hi, hin, A, hA, B, hB, hAB, hABi, E, hE, F, hF, hEF, rfl⟩
    · simp [hev, hsym x y]
    · simp [hev, hdiag x]
    · simpa [hev] using hnn x y
    · simpa [avgDistL, sub_nonneg] using hS i hi hin A hA B hB hAB hABi E hE F hF hEF

/-- **UPGMA cones are pointed polyhedral cones cut out by the step inequalities.** Let $X$ be a
finite set of $n$ taxa and $\pi_n \lessdot \cdots \lessdot \pi_1$ a maximal chain of partitions of
$X$, $\pi_i$ having $i$ blocks. Dissimilarity maps are the functions $d : X \times X \to \mathbb{R}$
with $d(x, y) = d(y, x) \ge 0$ and $d(x, x) = 0$, and the average linkage of two blocks is
$\bar d(C, D) = \frac{1}{|C|\,|D|} \sum_{x \in C,\, y \in D} d(x, y)$. The UPGMA cone
$\mathcal{P}(\pi)$, the closure in $\mathbb{R}^{X \times X}$ of the set of dissimilarity maps on
which UPGMA returns $\pi$ with ties broken in any way, is the set of dissimilarity maps $d$ such
that, for each $1 \le i < n$, the two blocks $A, B$ of $\pi_{i+1}$ merged in $\pi_i$ satisfy
$\bar d(A, B) \le \bar d(E, F)$ for all distinct blocks $E, F$ of $\pi_{i+1}$. It is a pointed
polyhedral cone: it is the set where finitely many linear functionals on
$\mathbb{R}^{X \times X}$ are nonnegative, and it contains no line.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Proposition 3.2,
p. 5; Theorem 3.1, p. 4)][davidson2012upgma]. -/
theorem upgmaCone_polyhedral {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π) :
    upgmaCone π = {d | IsDissimilarityMap d ∧ UpgmaStepInequalities d π} ∧
      ∃ K : PointedCone ℝ (X → X → ℝ), (K : Set (X → X → ℝ)) = upgmaCone π ∧
        K.DualFG LinearMap.id ∧ (K : ConvexCone ℝ (X → X → ℝ)).Salient := by
  refine ⟨upgmaCone_eq_setOf hπ, PointedCone.dual LinearMap.id (coneFunctionals π), ?_,
    PointedCone.DualFG.dual_of_finite _ (finite_coneFunctionals π), ?_⟩
  · ext d
    rw [upgmaCone_eq_setOf hπ]
    exact mem_dual_coneFunctionals_iff π d
  · intro x hx hx0 hnx
    rw [PointedCone.mem_toConvexCone] at hx hnx
    have h1 := ((mem_dual_coneFunctionals_iff π x).mp hx).1.2.2
    have h2 := ((mem_dual_coneFunctionals_iff π (-x)).mp hnx).1.2.2
    exact hx0 (funext fun a => funext fun b =>
      le_antisymm (by simpa using h2 a b) (h1 a b))

/-- **UPGMA reaches each partition of a maximal chain on its cone.** Let $\pi$ be a maximal chain
of partitions of a finite set $X$ of $n$ taxa and $d$ a map in the UPGMA cone $\mathcal{P}(\pi)$.
Then for each $1 \le i \le n$ some run of UPGMA on $d$, merging at each step two blocks of least
average linkage with suitably broken ties, reaches the partition $\pi_i$.

Source: [R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (Proposition 3.2,
p. 5)][davidson2012upgma], which describes by linear inequalities the dissimilarity maps for which
steps of UPGMA return a chain of partitions. -/
theorem upgmaReaches_of_mem_upgmaCone {π : ℕ → Finset (Finset X)} (hπ : IsMaximalChain π)
    {d : X → X → ℝ} (hd : d ∈ upgmaCone π) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card X) :
    ∃ c, UpgmaReaches d (π i) c := by
  rw [upgmaCone_eq_setOf hπ] at hd
  have key : ∀ k, k < Fintype.card X → ∃ c, UpgmaReaches d (π (Fintype.card X - k)) c := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, hπ.1]; exact ⟨_, UpgmaReaches.init⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      have hj : Fintype.card X - (k + 1) + 1 = Fintype.card X - k := by omega
      obtain ⟨A, hA, B, hB, hAB, heq⟩ := hπ.2 (Fintype.card X - (k + 1)) (by omega) (by omega)
      have hABi : A ∪ B ∈ π (Fintype.card X - (k + 1)) := heq ▸ Finset.mem_insert_self _ _
      have hmin := hd.2 _ (by omega) (by omega) A hA B hB hAB hABi
      rw [hj] at hA hB hmin heq
      exact ⟨_, heq ▸ UpgmaReaches.step hc hA hB hAB hmin⟩
  have := key (Fintype.card X - i) (by omega)
  rwa [Nat.sub_sub_self hin] at this

/-! ### Traversals, comb chains and UPGMA regions -/

/-- **Traversal of a partition.** A traversal of a family $P$ of subsets of a finite set $X$ is a
set $F$ of $\binom{|P|}{2}$ unordered pairs of elements of $X$ such that each pair in $F$ is
$\{x, y\}$ with $x$ and $y$ in two distinct members of $P$, and for any two distinct members
$B \ne B'$ of $P$ exactly one pair $\{x, y\} \in F$ has $x \in B$ and $y \in B'$.

Source: introduced here, for the traversals of [R. Davidson and S. Sullivant, *Polyhedral
Combinatorics of UPGMA Cones* (Definition 3.4, p. 6)][davidson2012upgma], which are defined there
for a partition. -/
def IsTraversal (P : Finset (Finset X)) (F : Finset (Sym2 X)) : Prop :=
  F.card = P.card.choose 2 ∧
    (∀ z ∈ F, ∃ B ∈ P, ∃ B' ∈ P, B ≠ B' ∧ ∃ x ∈ B, ∃ y ∈ B', z = s(x, y)) ∧
    ∀ B ∈ P, ∀ B' ∈ P, B ≠ B' → ∃! z, z ∈ F ∧ ∃ x ∈ B, ∃ y ∈ B', z = s(x, y)

/-- **Induced vector of a traversal.** For a family $P$ of subsets of a finite set $X$ and a set
$F$ of unordered pairs of elements of $X$, the induced vector $v(F)$ is the function on
$X \times X$ with $v(F)(x, y) = |B_x|\,|B_y|$ when $\{x, y\} \in F$ and $v(F)(x, y) = 0$
otherwise, where $|B_x|$ is the sum of the sizes of the members of $P$ containing $x$.

Source: introduced here, for the induced vector of [R. Davidson and S. Sullivant, *Polyhedral
Combinatorics of UPGMA Cones* (Definition 3.5, p. 6)][davidson2012upgma], which is defined there
for a traversal $F$ of a partition, with entry the product of the sizes of the blocks containing
$x$ and $y$ at each pair $\{x, y\} \in F$, and $0$ elsewhere. -/
noncomputable def inducedVector (P : Finset (Finset X)) (F : Finset (Sym2 X)) : X → X → ℝ :=
  fun x y => if s(x, y) ∈ F then
    ((∑ B ∈ P with x ∈ B, B.card : ℕ) : ℝ) * ((∑ B ∈ P with y ∈ B, B.card : ℕ) : ℝ) else 0

/-- **Comb chain.** A sequence $\pi$ of families of subsets of a set $X$ of $n$ taxa is a comb
chain when each of $\pi_1, \dots, \pi_n$ has at most one member with more than one element.

Source: introduced here, for the chains of the comb tree topology of [R. Davidson and
S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (proof of Corollary 4.3,
p. 10)][davidson2012upgma], whose partitions $\pi_s$ consist there of $s - 1$ singletons and one
block of $n - s + 1$ taxa. -/
def IsCombChain (π : ℕ → Finset (Finset X)) : Prop :=
  ∀ s, 1 ≤ s → s ≤ Fintype.card X → ((π s).filter fun B => 1 < B.card).card ≤ 1

/-- **Clusters of a chain.** The clusters of a sequence $\pi$ of families of subsets of a set $X$
of $n$ taxa are the members of $\pi_1, \dots, \pi_n$.

Source: introduced here, for the tree of a maximal chain of [R. Davidson and S. Sullivant,
*Polyhedral Combinatorics of UPGMA Cones* (§2, pp. 2–3)][davidson2012upgma], in which the two
blocks merged at each step are the leaf sets of the two subtrees below a vertex. -/
def chainClusters (π : ℕ → Finset (Finset X)) : Finset (Finset X) :=
  (Finset.Icc 1 (Fintype.card X)).biUnion π

/-- **UPGMA region.** For a family $H$ of subsets of a finite set $X$ of taxa, the UPGMA region
$\mathcal{P}(H)$ is the union of the UPGMA cones $\mathcal{P}(\pi)$ over the maximal chains $\pi$
of partitions of $X$ whose clusters, the members of $\pi_1, \dots, \pi_n$, are exactly the
members of $H$.

Source: introduced here, for the UPGMA region $\mathcal{P}(T)$ of a rooted tree $T$ of
[R. Davidson and S. Sullivant, *Polyhedral Combinatorics of UPGMA Cones* (§3,
p. 4)][davidson2012upgma], defined there as the closure of the set of dissimilarity maps on which
UPGMA returns $T$ and equated there with the union of the cones of the chains whose tree is
$T$. -/
def upgmaRegion (H : Finset (Finset X)) : Set (X → X → ℝ) :=
  ⋃ (π : ℕ → Finset (Finset X)) (_ : IsMaximalChain π ∧ chainClusters π = H), upgmaCone π

end Cslib.Bioinformatics.Phylogenetics.UPGMACones
