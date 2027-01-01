/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
public import Domains.Biology.ComputationalBiology.TBRDistanceShared

/-!
# Agreement forests of several trees, subtree and chain reductions

The maximum agreement forest problem for a family of `t ≥ 2` binary phylogenetic trees on a
common set of taxa, all unrooted or all rooted, with the two reduction rules used to bound the
size of a kernel: the subtree reduction and the chain reduction.

Unrooted trees are `UnrootedBinaryTree X` (a tree whose leaves are labelled bijectively by the
taxa `X` and whose other vertices have degree three). A rooted binary phylogenetic tree on `X` is
the `ρ`-augmented unrooted tree on `Y = X ∪ {ρ}` (Bordewich and Semple 2005, Section 2: the root is
regarded as a leaf `ρ` at the end of a pendant edge); the taxa are the elements of `Y` other than
`ρ`. The minimal subtree `T[B]` spanning a block `B` is `spanVerts T B`; it is the same in the
rooted and the unrooted view. The restriction `T|B` is compared through the quartets
(`DisplaysQuartet`) that `T` displays on `B`, which determine it, and, for rooted trees, through
the rooted triplets `ab|c`, that is, the quartets `ab|cρ` (`RootedRestrictionsAgree`).

## Main definitions

* `IsAgreementForestOf`, `IsRootedAgreementForestOf`: an agreement forest of a family of trees,
  a partition of the taxa into blocks that induce the same topology in every tree, with
  vertex-disjoint spanned subtrees.
* `InducesCommonPendantSubtree`: a set of taxa that induces a common pendant subtree.
* `IsChain`, `IsRootedChain`, `IsCommonChain`, `IsCommonRootedChain`: chains of taxa.
* `IsRestrictionOf`: a tree is the restriction `T|S` of a tree to a set of taxa `S`.
* `chainLength`, `unrootedKernelBound`, `rootedKernelBound`: the chain length `r` and the bounds on
  the number of taxa.

## Main results

* `unrootedKernelBound_two`: for `t = 2` trees the unrooted bound is `15 k - 24`.
* `rootedKernelBound_two`: for `t = 2` trees the rooted bound is `13 k_r - 16`.

## References

* S. Kelk, R. Meuwese, L. van Iersel, *A kernel for the maximum agreement forest problem on
  multiple binary phylogenetic trees*, Journal of Graph Algorithms and Applications 30 (2026),
  no. 1, 363–383, <https://doi.org/10.7155/jgaa.v30i1.3194>; open copy arXiv:2602.22281,
  <https://doi.org/10.48550/arXiv.2602.22281> (version 3, whose numbering is that of the journal):
  Section 2 (blocks, chains, agreement forests), Section 3 (the subtree and chain reduction
  rules), Section 4 (the unrooted kernel).
* M. Bordewich and C. Semple, *On the computational complexity of the rooted subtree prune and
  regraft distance*, Annals of Combinatorics 8 (2005), 409–423,
  <https://doi.org/10.1007/s00026-004-0229-z>, Section 2.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted
  (RootedRestrictionsAgree)
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted (RestrictionsAgree)

variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}

/-! ### Unrooted trees -/

/-- An **unrooted agreement forest** of the family `Ts` of unrooted binary phylogenetic trees on
`X`: a partition `F` of `X` into blocks such that every block induces the same topology in all the
trees (`T|B = T'|B`, `RestrictionsAgree`: the same quartets on `B`) and the minimal subtrees spanned
by two different blocks are vertex-disjoint in every tree. The size of the forest is `F.parts.card`.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 2, Definition 1. -/
def IsAgreementForestOf (Ts : Fin t → UnrootedBinaryTree X)
    (F : Finpartition (Finset.univ : Finset X)) : Prop :=
  (∀ B ∈ F.parts, ∀ i j, RestrictionsAgree (Ts i) (Ts j) B) ∧
  ∀ i, ∀ B ∈ F.parts, ∀ B' ∈ F.parts, B ≠ B' →
    Disjoint (spanVerts (Ts i) B) (spanVerts (Ts i) B')

/-- The set `S` of taxa **induces a common pendant subtree** of the family `Ts`: `T[S]` is pendant
in every tree (`S` is a side of an edge) and `T[S] = T'[S]` for every two trees with `T[S]` rooted
at the attachment edge, that is, `ab|c` is the rooted triplet of `T[S]` for the same `a, b, c ∈ S`
in all the trees (the quartets `ab|cx` with a taxon `x ∉ S` agree).

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 3. -/
def InducesCommonPendantSubtree (Ts : Fin t → UnrootedBinaryTree X) (S : Finset X) : Prop :=
  (∀ i, S ∈ edgeSplits (Ts i)) ∧
    ∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ x, x ∉ S → [a, b, c].Nodup →
      (DisplaysQuartet (Ts i) a b c x ↔ DisplaysQuartet (Ts j) a b c x)

/-- The tree `T'` on the taxa `S` is the **restriction** `T|S` of the tree `T` on `X` to `S`: the
two display the same quartets on `S`. -/
def IsRestrictionOf {S : Finset X} (T' : UnrootedBinaryTree {x // x ∈ S})
    (T : UnrootedBinaryTree X) : Prop :=
  ∀ a b c d : {x // x ∈ S}, [a, b, c, d].Nodup →
    (DisplaysQuartet T' a b c d ↔ DisplaysQuartet T (a : X) b c d)

/-- The sequence `x` of `m` distinct taxa is a **chain** in the unrooted tree `T`: for each `i` with
`i + 1 < m` the parent of `x i` (the neighbour of its leaf) is equal or adjacent to the parent of
`x (i + 1)`, and the parents never return to a vertex that they have left. So, after repetitions are
contracted, the parents form a simple path of `T`; since `T` is binary, `x i` and `x (i + 1)` share
a parent only if they are the first two or the last two taxa of the sequence. Reversing a chain
gives a chain.

The source states only the first condition and gives the shared parents at the two ends as its
consequence. The second condition excludes the exceptions. Among sequences of at least four taxa
they occur only in trees on four taxa: in `13|24` and in `14|23` the parents of `1, 2, 3, 4` go to
and fro between the two inner vertices. With such sequences as chains, the chain reduction would not
be safe: `1, 2, 3, 4` is a chain in `12|34`, and each of the two trees agrees with `12|34` on
`1, 2, 3` but not on all four taxa.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 2. -/
def IsChain (T : UnrootedBinaryTree X) {m : ℕ} (x : Fin m → X) : Prop :=
  Function.Injective x ∧
    (∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ p q : T.V,
      T.G.Adj (T.label (x i) : T.V) p → T.G.Adj (T.label (x j) : T.V) q → p = q ∨ T.G.Adj p q) ∧
    ∀ i j l : Fin m, i < j → j < l → ∀ p q : T.V, T.G.Adj (T.label (x i) : T.V) p →
      T.G.Adj (T.label (x l) : T.V) p → T.G.Adj (T.label (x j) : T.V) q → q = p

/-- A **common chain** of the family `Ts`: a chain in every tree. -/
def IsCommonChain (Ts : Fin t → UnrootedBinaryTree X) {m : ℕ} (x : Fin m → X) : Prop :=
  ∀ i, IsChain (Ts i) x

omit [Fintype X] [DecidableEq X] in
-- Reversing a chain gives a chain: that the parents of consecutive taxa are equal or adjacent, and
-- that the parents never return to a vertex they have left, are symmetric conditions (the remark of
-- the source, Section 2).
theorem IsChain.rev {T : UnrootedBinaryTree X} {m : ℕ} {x : Fin m → X} (h : IsChain T x) :
    IsChain T (x ∘ Fin.rev) := by
  refine ⟨h.1.comp Fin.rev_injective, fun i j hij p q hp hq => ?_, fun i j l hij hjl p q hp hl hq =>
    h.2.2 (Fin.rev l) (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.2 hjl) (Fin.rev_lt_rev.2 hij) p q
      hl hp hq⟩
  have hji : ((Fin.rev j : Fin m) : ℕ) + 1 = (Fin.rev i : Fin m) := by
    simp only [Fin.val_rev]
    omega
  rcases h.2.1 (Fin.rev j) (Fin.rev i) hji.symm q p hq hp with h' | h'
  · exact Or.inl h'.symm
  · exact Or.inr h'.symm

/-- The taxa that remain after the chain reduction of the `m`-chain `x` to its first `r` taxa: all
the taxa except `x r, …, x (m - 1)` (the taxa `x_{r+1}, …, x_m` in one-based numbering).

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 3.1. -/
def chainTruncation {m : ℕ} (x : Fin m → X) (r : ℕ) : Finset X :=
  Finset.univ.filter fun y => ¬ ∃ i : Fin m, r ≤ (i : ℕ) ∧ x i = y

/-- The chain length `r = min {max {k, 3}, t + 1}` of the chain reduction rule for the target
`k` and `t` trees. -/
def chainLength (k t : ℕ) : ℕ :=
  min (max k 3) (t + 1)

/-- The bound `4 t r k - 4 t r - 3 r k`, with `r = chainLength k t`, on the number of taxa of a
reduced unrooted instance: `t ≥ 2` pairwise non-isomorphic trees with an agreement forest of size at
most `k`, `k ≥ 2`, to which neither reduction rule applies. It does not bound the other instances:
two identical trees on `20` taxa have an agreement forest with one block, and the bound for
`k = t = 2` is `6`.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 4, Theorem 1. -/
def unrootedKernelBound (k t : ℕ) : ℤ :=
  4 * t * chainLength k t * k - 4 * t * chainLength k t - 3 * chainLength k t * k

omit [Fintype X] [DecidableEq X] in
-- The subtree spanned by one taxon is its leaf.
theorem spanVerts_singleton (T : UnrootedBinaryTree X) (x : X) :
    spanVerts T {x} = {(T.label x : T.V)} := by
  ext v
  simp only [spanVerts, Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain rfl := (SimpleGraph.Walk.isPath_iff_nil.1 hp).eq_nil
    simpa using hv
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩

-- The partition into single taxa is an agreement forest of every family of trees, of size the
-- number of taxa.
theorem isAgreementForestOf_bot (Ts : Fin t → UnrootedBinaryTree X) :
    IsAgreementForestOf Ts (⊥ : Finpartition (Finset.univ : Finset X)) := by
  refine ⟨fun B hB i j => ?_, fun i B hB B' hB' hne => ?_⟩
  · intro a ha b hb c hc d hd hnd
    rw [Finpartition.parts_bot, Finset.mem_map] at hB
    obtain ⟨y, -, rfl⟩ := hB
    simp only [Function.Embedding.coeFn_mk, Finset.mem_singleton] at ha hb
    subst ha; subst hb
    simp at hnd
  · rw [Finpartition.parts_bot, Finset.mem_map] at hB hB'
    obtain ⟨y, -, rfl⟩ := hB
    obtain ⟨y', -, rfl⟩ := hB'
    simp only [Function.Embedding.coeFn_mk] at hne ⊢
    rw [spanVerts_singleton, spanVerts_singleton, Set.disjoint_singleton]
    intro h
    exact hne (by rw [((Ts i).label.injective (Subtype.ext h))])

/-! ### Rooted trees -/

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A **rooted agreement forest** of the family `Ts` of rooted binary phylogenetic trees, given as
`ρ`-augmented unrooted trees on `Y`: a partition `F` of the taxa `Y \ {ρ}` into blocks such that
every block induces the same rooted topology in all the trees (the same rooted triplets,
`RootedRestrictionsAgree`) and the minimal subtrees spanned by two different blocks are
vertex-disjoint in every tree. The root `ρ` is in no block, unlike the forests of Bordewich and
Semple (`IsRootedAgreementForest`, where `ρ` is in a block).

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 2 (rooted agreement forests). -/
def IsRootedAgreementForestOf (ρ : Y) (Ts : Fin t → UnrootedBinaryTree Y)
    (F : Finpartition (Finset.univ.erase ρ : Finset Y)) : Prop :=
  (∀ B ∈ F.parts, ∀ i j, RootedRestrictionsAgree ρ (Ts i) (Ts j) B) ∧
  ∀ i, ∀ B ∈ F.parts, ∀ B' ∈ F.parts, B ≠ B' →
    Disjoint (spanVerts (Ts i) B) (spanVerts (Ts i) B')

/-- The sequence `x` of `m` distinct taxa is a **chain** in the rooted tree `T` (`ρ`-augmented):
for each `i` with `i + 1 < m` the parent of `x i` is equal to the parent of `x (i + 1)`, or adjacent
to it and closer to the root `ρ`. Chains of rooted trees are oriented, starting with the taxon
closest to the root; as the distance to the root never decreases, the parents never return to a
vertex that they have left.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 2. -/
def IsRootedChain (ρ : Y) (T : UnrootedBinaryTree Y) {m : ℕ} (x : Fin m → Y) : Prop :=
  Function.Injective x ∧ (∀ i, x i ≠ ρ) ∧ ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ p q : T.V,
    T.G.Adj (T.label (x i) : T.V) p → T.G.Adj (T.label (x j) : T.V) q →
      p = q ∨ (T.G.Adj p q ∧ T.G.dist (T.label ρ : T.V) p < T.G.dist (T.label ρ : T.V) q)

/-- A **common chain** of the family `Ts` of rooted trees: a chain in every tree (with the same
orientation). -/
def IsCommonRootedChain (ρ : Y) (Ts : Fin t → UnrootedBinaryTree Y) {m : ℕ} (x : Fin m → Y) :
    Prop :=
  ∀ i, IsRootedChain ρ (Ts i) x

-- The partition into single taxa is a rooted agreement forest of every family of rooted trees, of
-- size the number of taxa.
theorem isRootedAgreementForestOf_bot (ρ : Y) (Ts : Fin t → UnrootedBinaryTree Y) :
    IsRootedAgreementForestOf ρ Ts (⊥ : Finpartition (Finset.univ.erase ρ : Finset Y)) := by
  refine ⟨fun B hB i j a ha b hb c hc hnd => ?_, fun i B hB B' hB' hne => ?_⟩
  · rw [Finpartition.parts_bot, Finset.mem_map] at hB
    obtain ⟨y, -, rfl⟩ := hB
    simp only [Function.Embedding.coeFn_mk, Finset.mem_singleton] at ha hb
    subst ha; subst hb
    simp at hnd
  · rw [Finpartition.parts_bot, Finset.mem_map] at hB hB'
    obtain ⟨y, -, rfl⟩ := hB
    obtain ⟨y', -, rfl⟩ := hB'
    simp only [Function.Embedding.coeFn_mk] at hne ⊢
    rw [spanVerts_singleton, spanVerts_singleton, Set.disjoint_singleton]
    intro h
    exact hne (by rw [((Ts i).label.injective (Subtype.ext h))])

/-- The set `S` of taxa (other than `ρ`) **induces a common pendant subtree** of the family `Ts` of
rooted trees: it is a side of an edge in every tree (`T[S]` is pendant) and has the same rooted
topology in all the trees. -/
def InducesCommonRootedPendantSubtree (ρ : Y) (Ts : Fin t → UnrootedBinaryTree Y)
    (S : Finset Y) : Prop :=
  ρ ∉ S ∧ InducesCommonPendantSubtree Ts S

/-- The bound `(2 t r + 1) (k_r - 1) - r`, with `r = chainLength k_r t`, on the number of taxa of a
reduced rooted instance: `t ≥ 2` pairwise non-isomorphic rooted trees with a rooted agreement forest
of size at most `k_r`, `k_r ≥ 2`, to which neither reduction rule applies. It does not bound the
other instances: two identical rooted trees on `20` taxa have a rooted agreement forest with one
block, and the bound for `k_r = t = 2` is `10`.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Theorem 2 (with Lemmas 6 and 7). -/
def rootedKernelBound (kr t : ℕ) : ℤ :=
  (2 * t * chainLength kr t + 1) * (kr - 1) - chainLength kr t

-- For two trees the chain length is `3` when the target is `k ≥ 3`.
theorem chainLength_two (k : ℕ) : chainLength k 2 = 3 := by
  simp only [chainLength]
  omega

/-- For two trees the unrooted bound is `15 k - 24 = 15 d - 9` with `d = k - 1`.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Section 4, Theorem 1 (derived here). -/
theorem unrootedKernelBound_two (k : ℕ) : unrootedKernelBound k 2 = 15 * k - 24 := by
  rw [unrootedKernelBound, chainLength_two]
  push_cast
  ring

/-- For two trees the rooted bound is `13 k_r - 16`.

Source: Kelk–Meuwese–van Iersel (arXiv:2602.22281v3), Theorem 2 (derived here). -/
theorem rootedKernelBound_two (kr : ℕ) : rootedKernelBound kr 2 = 13 * kr - 16 := by
  rw [rootedKernelBound, chainLength_two]
  push_cast
  ring

end Domains.Biology.ComputationalBiology.MultiTreeAgreementForest
