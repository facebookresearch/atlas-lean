/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
public import Mathlib.Data.Multiset.Sort
import Domains.Biology.Phylogenetics.MultipleConsensusTrees

/-!
# Split sizes and the balance of unrooted trees

Every edge of an unrooted binary phylogenetic tree `T` on a finite set `X` of `n` taxa splits `X`
into the taxa on its two sides. The splits whose two sides both have at least two taxa form the
set `Σ*(T)` of non-trivial splits (`nontrivialSplits`); the size `‖A | B‖ = min(|A|, |B|)` of a
split is the number of taxa on its smaller side (`splitSize`). Fischer and Liebscher measure the
balance of `T` through the functionals `Φ_f(T) = ∑_{σ ∈ Σ*(T)} f(‖σ‖)` (`splitFunctional`) and
through the sizes of the non-trivial splits listed in increasing order, the split size sequence
`s(T)` (`splitSizeSeq`): `T` is more balanced than `T'` when `s(T)` lies below `s(T')` term by
term (`MoreBalanced`). Caterpillars (`IsCaterpillar`) are the extreme unbalanced trees, and the
trees minimizing suitable functionals are semi-regular (`IsSemiRegular`). For all unrooted
phylogenetic trees, binary or not, `phyloNontrivialSplits`, `phyloSplitFunctional` and
`IsBinaryCaterpillar` give the non-trivial splits, the functional `Φ_f` and the binary
caterpillars. The statements not proved here (over all unrooted phylogenetic trees, binary
caterpillars maximize `Φ_f` for non-negative, non-decreasing `f`, and only they do for strictly
increasing `f` with `0 < f(2)`; caterpillars exist; and every minimizer of `Φ_f` for strictly
increasing, strictly concave `f` with `f(3) < 2 f(2)` is semi-regular) are in
`WantedExt.Biology.Phylogenetics.UnrootedSplitBalanceWanted`.

## Main results

* `card_nontrivialSplits`: a tree on `n` taxa has `n - 3` non-trivial splits.
* `moreBalanced_iff_splitFunctional_le`: `T` is more balanced than `T'` exactly when
  `Φ_f(T) ≤ Φ_f(T')` for every non-negative non-decreasing `f` (Fischer and Liebscher,
  Theorem 2).
* `forall₂_splitSizeSeq_le_caterpillar`: `s(T)_i ≤ ⌊(i + 3)/2⌋` for every term of every split
  size sequence (Fischer and Liebscher, Theorem 3).
* `splitSizeSeq_of_isCaterpillar`: a caterpillar has `s(T)_i = ⌊(i + 3)/2⌋` (Fischer and
  Liebscher, §4 and Theorem 3).
* `splitFunctional_le_of_isCaterpillar`: caterpillars maximize `Φ_f` over binary trees for every
  non-decreasing `f` (Fischer and Liebscher, Theorem 1).
* `exists_getLast_splitSizeSeq`: the largest size `t` of a non-trivial split satisfies
  `⌈n/3⌉ ≤ t ≤ ⌊n/2⌋` for `n ≥ 4` (Fischer and Liebscher, Lemma 5).

## Implementation notes

The binary trees are `UnrootedBinaryTree X` (every vertex has degree one or three), and all
unrooted phylogenetic trees are `UnrootedPhyloTree X` of
`Domains/Biology/ComputationalBiology/NoCommonMechanismParsimonyIsGreatestCharProbUnrooted.lean`
(leaves labelled bijectively by `X`, other vertices of degree at least three). A split is stored as
the unordered pair `s(A, Aᶜ)` of its sides, read off the sides of the edges. The functions `f` are
arbitrary maps `ℕ → ℝ`; `Φ_f` only reads their values at sizes of non-trivial splits, which lie in
`{2, …, ⌊n/2⌋}` (`mem_splitSizeSeq`), where the source takes `f : {2, …, ⌊n/2⌋} → ℝ≥0`.

## References

* M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1 (2015),
  §2, pp. 2–3; Theorem 1, p. 3; Definition 1, p. 5; Theorem 2, p. 6; Theorem 3, p. 7;
  display (4), pp. 11–12; Lemma 5, p. 13.
-/

public section

namespace Domains.Biology.Phylogenetics.UnrootedSplitBalance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.MultipleConsensusTrees
  (card_internalClusters_clusterSet_add_three)

/-- **Size of a split.** For an unordered pair $\{A, B\}$ of finite sets,
$\lVert A \mid B \rVert = \min(|A|, |B|)$; for a split $A \mid B$ of a set of taxa, this is the
number of taxa on its smaller side.

Source: introduced here, for the size of a split of M. Fischer and V. Liebscher, *On the Balance
of Unrooted Trees*, arXiv:1510.07882v1 (2015), §2, p. 3, which is defined there for splits of the
set of taxa. -/
def splitSize {α : Type*} : Sym2 (Finset α) → ℕ :=
  Sym2.lift ⟨fun A B => min A.card B.card, fun _ _ => min_comm _ _⟩

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Non-trivial splits of an unrooted binary tree.** Let $T$ be an unrooted binary
phylogenetic tree on a finite set $X$ of taxa. Each edge of $T$ splits $X$ into the taxa on its
two sides, $A$ and $X \setminus A$. The set $\Sigma^*(T)$ of non-trivial splits of $T$ consists of
the splits of the edges for which both $A$ and $X \setminus A$ have at least two taxa, each
recorded as the unordered pair $\{A, X \setminus A\}$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §2, p. 3, where $\Sigma^*(\tau)$ is defined for every unrooted phylogenetic tree
$\tau$. -/
noncomputable def nontrivialSplits (T : UnrootedBinaryTree X) : Finset (Sym2 (Finset X)) :=
  ((edgeSplits T).filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card).image fun A => s(A, Aᶜ)

/-- **Split-size functional.** Let $T$ be an unrooted binary phylogenetic tree on a finite set
$X$ of taxa. Each edge of $T$ splits $X$ into the taxa on its two sides, $A \mid (X \setminus A)$;
the non-trivial splits of $T$, forming the set $\Sigma^*(T)$, are those with at least two taxa on
each side, and the size of a split $\sigma = A \mid (X \setminus A)$ is
$\lVert \sigma \rVert = \min(|A|, |X \setminus A|)$. For a function
$f : \mathbb{N} \to \mathbb{R}$,

$$\Phi_f(T) = \sum_{\sigma \in \Sigma^*(T)} f(\lVert \sigma \rVert),$$

the sum of the values of $f$ at the sizes of the non-trivial splits of $T$.

Source: introduced here, for the functional $\Phi_f$ of M. Fischer and V. Liebscher, *On the
Balance of Unrooted Trees*, arXiv:1510.07882v1 (2015), §1, p. 1, and §2, p. 3, which is defined
there for $f : \{2, \dots, \lfloor n/2 \rfloor\} \to \mathbb{R}_{\ge 0}$, where $n$ is the
number of taxa, and for every unrooted phylogenetic tree. -/
noncomputable def splitFunctional (f : ℕ → ℝ) (T : UnrootedBinaryTree X) : ℝ :=
  ∑ σ ∈ nontrivialSplits T, f (splitSize σ)

/-- **Split size sequence.** For an unrooted binary phylogenetic tree $T$ on a finite set $X$ of
taxa, the split size sequence $s(T)$ lists, in increasing order and with repetitions, the sizes
$\min(|A|, |X \setminus A|)$ of the non-trivial splits $A \mid (X \setminus A)$ of $T$: the
divisions of $X$ into the taxa on the two sides of an edge of $T$ with at least two taxa on each
side.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Definition 1, p. 5. -/
noncomputable def splitSizeSeq (T : UnrootedBinaryTree X) : List ℕ :=
  Multiset.sort ((nontrivialSplits T).val.map splitSize) (· ≤ ·)

/-- **More balanced trees.** For an unrooted binary phylogenetic tree $T$ on a finite set $X$ of
taxa, let $s(T)$ list, in increasing order and with repetitions, the sizes
$\min(|A|, |X \setminus A|)$ of its non-trivial splits $A \mid (X \setminus A)$: the divisions of
$X$ into the taxa on the two sides of an edge of $T$ with at least two taxa on each side. For two
such trees $T$ and $T'$ on $X$, $T$ is more balanced than $T'$, written $T \prec T'$, when $s(T)$
and $s(T')$ have the same length and $s(T)_i \le s(T')_i$ for every index $i$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §4, p. 6. -/
def MoreBalanced (T T' : UnrootedBinaryTree X) : Prop :=
  List.Forall₂ (· ≤ ·) (splitSizeSeq T) (splitSizeSeq T')

/-- **Caterpillars.** An unrooted binary phylogenetic tree $T$ is a caterpillar when it has two
leaves, with distinct labels $x \ne y$, such that every vertex of $T$ lies on the path between
these two leaves or is adjacent to a vertex of that path. A vertex $v$ lies on the path from $u$
to $w$ when $d(u, v) + d(v, w) = d(u, w)$, for the path-length distance $d$ of $T$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §2, p. 2. -/
def IsCaterpillar (T : UnrootedBinaryTree X) : Prop :=
  ∃ x y : X, x ≠ y ∧ ∀ v : T.V,
    T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y) ∨
      ∃ u : T.V, T.G.dist (T.label x) u + T.G.dist u (T.label y) =
        T.G.dist (T.label x) (T.label y) ∧ T.G.Adj u v

/-- **Semi-regular trees.** Let $T$ be an unrooted binary phylogenetic tree with path-length
distance $d$. Take two distinct vertices $u \ne w$, two distinct neighbours $a \ne b$ of $u$ with
$d(a, w) = d(b, w) = d(u, w) + 1$, and two distinct neighbours $c \ne e$ of $w$ with
$d(c, u) = d(e, u) = d(w, u) + 1$. Removing the edge from $u$ to $a$ leaves a subtree containing
$a$; let $x_1$ be its number of taxa, and define $x_2$, $x_3$ and $x_4$ in the same way for the
edges from $u$ to $b$, from $w$ to $c$ and from $w$ to $e$. The tree $T$ is semi-regular when for
every such choice with $x_1 \le x_2$ and $x_3 \le x_4$, also $x_2 \le x_3$ or $x_4 \le x_1$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §4, display (4), pp. 11–12. -/
def IsSemiRegular (T : UnrootedBinaryTree X) : Prop :=
  ∀ u w a b c e : T.V, u ≠ w →
    T.G.Adj u a → T.G.Adj u b → a ≠ b →
    T.G.dist a w = T.G.dist u w + 1 → T.G.dist b w = T.G.dist u w + 1 →
    T.G.Adj w c → T.G.Adj w e → c ≠ e →
    T.G.dist c u = T.G.dist w u + 1 → T.G.dist e u = T.G.dist w u + 1 →
    (edgeSide T u a).card ≤ (edgeSide T u b).card →
    (edgeSide T w c).card ≤ (edgeSide T w e).card →
    (edgeSide T u b).card ≤ (edgeSide T w c).card ∨
      (edgeSide T w e).card ≤ (edgeSide T u a).card

/-! ### All unrooted phylogenetic trees -/

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (UnrootedPhyloTree)

/-- **Non-trivial splits of an unrooted phylogenetic tree.** Let $T$ be an unrooted phylogenetic
tree on a finite set $X$ of taxa: a finite tree whose leaves are labelled bijectively by $X$ and
whose other vertices have degree at least three. Each edge of $T$ splits $X$ into the taxa on its
two sides, $A$ and $X \setminus A$. The non-trivial splits of $T$ are the splits of the edges for
which both $A$ and $X \setminus A$ have at least two taxa, each recorded as the unordered pair
$\{A, X \setminus A\}$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §2, p. 3. -/
noncomputable def phyloNontrivialSplits (T : UnrootedPhyloTree X) : Finset (Sym2 (Finset X)) :=
  -- the edge sides as in `edgeSide`/`edgeSplits` of CSLibExt/Bioinformatics/Phylogenetics/Splits
  ((((Finset.univ ×ˢ Finset.univ).filter fun e : T.V × T.V => T.G.Adj e.1 e.2).image fun e =>
      Finset.univ.filter fun x => T.G.dist (T.label x) e.2 < T.G.dist (T.label x) e.1).filter
    fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card).image fun A => s(A, Aᶜ)

/-- **Split-size functional on unrooted phylogenetic trees.** Let $T$ be an unrooted
phylogenetic tree on a finite set $X$ of taxa: a finite tree whose leaves are labelled bijectively
by $X$ and whose other vertices have degree at least three. Its non-trivial splits are the
divisions $A \mid (X \setminus A)$ of $X$ into the taxa on the two sides of an edge of $T$ with at
least two taxa on each side, and the size of such a split $\sigma$ is
$\lVert \sigma \rVert = \min(|A|, |X \setminus A|)$. For a function
$f : \mathbb{N} \to \mathbb{R}$, $\Phi_f(T)$ is the sum of $f(\lVert \sigma \rVert)$ over the
non-trivial splits $\sigma$ of $T$.

Source: introduced here, for the functional $\Phi_f$ of M. Fischer and V. Liebscher, *On the
Balance of Unrooted Trees*, arXiv:1510.07882v1 (2015), §1, p. 1, and §2, p. 3, which is defined
there for $f : \{2, \dots, \lfloor n/2 \rfloor\} \to \mathbb{R}_{\ge 0}$, where $n$ is the
number of taxa. -/
noncomputable def phyloSplitFunctional (f : ℕ → ℝ) (T : UnrootedPhyloTree X) : ℝ :=
  ∑ σ ∈ phyloNontrivialSplits T, f (splitSize σ)

/-- **Binary caterpillars among unrooted phylogenetic trees.** Let $T$ be an unrooted
phylogenetic tree on $X$: a finite tree whose leaves are labelled bijectively by $X$ and whose
other vertices have degree at least three. It is a binary caterpillar when every vertex that is
not a leaf has degree three, and $T$ has two leaves, with distinct labels $x \ne y$, such that
every vertex of $T$ lies on the path between these two leaves or is adjacent to a vertex of that
path. A vertex $v$ lies on the path from $u$ to $w$ when $d(u, v) + d(v, w) = d(u, w)$, for the
path-length distance $d$ of $T$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §2, p. 2. -/
def IsBinaryCaterpillar (T : UnrootedPhyloTree X) : Prop :=
  (∀ v, v ∉ Set.range T.label → T.G.degree v = 3) ∧
    ∃ x y : X, x ≠ y ∧ ∀ v : T.V,
      T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y) ∨
        ∃ u : T.V, T.G.dist (T.label x) u + T.G.dist u (T.label y) =
          T.G.dist (T.label x) (T.label y) ∧ T.G.Adj u v

/-! ### Unfolding the definitions -/

-- Unfolds `nontrivialSplits`.
theorem nontrivialSplits_def (T : UnrootedBinaryTree X) :
    nontrivialSplits T =
      ((edgeSplits T).filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card).image fun A => s(A, Aᶜ) := by
  rw [nontrivialSplits]

-- Unfolds `splitFunctional`.
theorem splitFunctional_def (f : ℕ → ℝ) (T : UnrootedBinaryTree X) :
    splitFunctional f T = ∑ σ ∈ nontrivialSplits T, f (splitSize σ) := by
  rw [splitFunctional]

-- Unfolds `splitSizeSeq`.
theorem splitSizeSeq_def (T : UnrootedBinaryTree X) :
    splitSizeSeq T = Multiset.sort ((nontrivialSplits T).val.map splitSize) (· ≤ ·) := by
  rw [splitSizeSeq]

-- Unfolds `MoreBalanced`.
theorem moreBalanced_iff (T T' : UnrootedBinaryTree X) :
    MoreBalanced T T' ↔ List.Forall₂ (· ≤ ·) (splitSizeSeq T) (splitSizeSeq T') :=
  Iff.rfl

omit [Fintype X] [DecidableEq X] in
-- Unfolds `IsCaterpillar`.
theorem isCaterpillar_iff (T : UnrootedBinaryTree X) :
    IsCaterpillar T ↔ ∃ x y : X, x ≠ y ∧ ∀ v : T.V,
      T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y) ∨
        ∃ u : T.V, T.G.dist (T.label x) u + T.G.dist u (T.label y) =
          T.G.dist (T.label x) (T.label y) ∧ T.G.Adj u v :=
  Iff.rfl

omit [DecidableEq X] in
-- Unfolds `IsSemiRegular`.
theorem isSemiRegular_iff (T : UnrootedBinaryTree X) :
    IsSemiRegular T ↔ ∀ u w a b c e : T.V, u ≠ w →
      T.G.Adj u a → T.G.Adj u b → a ≠ b →
      T.G.dist a w = T.G.dist u w + 1 → T.G.dist b w = T.G.dist u w + 1 →
      T.G.Adj w c → T.G.Adj w e → c ≠ e →
      T.G.dist c u = T.G.dist w u + 1 → T.G.dist e u = T.G.dist w u + 1 →
      (edgeSide T u a).card ≤ (edgeSide T u b).card →
      (edgeSide T w c).card ≤ (edgeSide T w e).card →
      (edgeSide T u b).card ≤ (edgeSide T w c).card ∨
        (edgeSide T w e).card ≤ (edgeSide T u a).card :=
  Iff.rfl

-- Unfolds `phyloNontrivialSplits`.
theorem phyloNontrivialSplits_def (T : UnrootedPhyloTree X) :
    phyloNontrivialSplits T =
      ((((Finset.univ ×ˢ Finset.univ).filter fun e : T.V × T.V => T.G.Adj e.1 e.2).image fun e =>
          Finset.univ.filter fun x => T.G.dist (T.label x) e.2 < T.G.dist (T.label x) e.1).filter
        fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card).image fun A => s(A, Aᶜ) := by
  rw [phyloNontrivialSplits]

-- Unfolds `phyloSplitFunctional`.
theorem phyloSplitFunctional_def (f : ℕ → ℝ) (T : UnrootedPhyloTree X) :
    phyloSplitFunctional f T = ∑ σ ∈ phyloNontrivialSplits T, f (splitSize σ) := by
  rw [phyloSplitFunctional]

omit [Fintype X] [DecidableEq X] in
-- Unfolds `IsBinaryCaterpillar`.
theorem isBinaryCaterpillar_iff (T : UnrootedPhyloTree X) :
    IsBinaryCaterpillar T ↔ (∀ v, v ∉ Set.range T.label → T.G.degree v = 3) ∧
      ∃ x y : X, x ≠ y ∧ ∀ v : T.V,
        T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y) ∨
          ∃ u : T.V, T.G.dist (T.label x) u + T.G.dist u (T.label y) =
            T.G.dist (T.label x) (T.label y) ∧ T.G.Adj u v :=
  Iff.rfl

/-! ### Basic properties -/

-- The size of the split `s(A, B)` is `min |A| |B|`.
@[simp]
theorem splitSize_mk {α : Type*} (A B : Finset α) : splitSize s(A, B) = min A.card B.card := by
  simp only [splitSize, Sym2.lift_mk]

-- The non-trivial splits are the splits of the non-trivial clusters seen from any leaf `a`.
theorem nontrivialSplits_eq_image_clusterSet (T : UnrootedBinaryTree X) (a : X) :
    nontrivialSplits T =
      ((clusterSet T a).filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card).image fun C => s(C, Cᶜ) := by
  rw [nontrivialSplits, ← splitSet_eq_edgeSplits T a, splitSet, Finset.filter_union,
    Finset.image_union, Finset.union_eq_left]
  intro σ hσ
  simp only [Finset.mem_image, Finset.mem_filter] at hσ ⊢
  obtain ⟨A, ⟨⟨C, hC, rfl⟩, h1, h2⟩, rfl⟩ := hσ
  rw [compl_compl] at h2 ⊢
  exact ⟨C, ⟨hC, h2, h1⟩, Sym2.eq_swap⟩

-- A taxon set with both sides of size at least two needs at least four taxa.
private theorem four_le_card {A : Finset X} (h : 2 ≤ A.card ∧ 2 ≤ Aᶜ.card) :
    4 ≤ Fintype.card X := by
  have := Finset.card_compl A
  have := Finset.card_le_univ A
  omega

open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters) in
-- Seen from `a`, the non-trivial clusters are the internal clusters of `RobinsonFouldsLCA`:
-- for a cluster `C` of the other taxa, `2 ≤ |Cᶜ|` says that `C` is not all of them.
private theorem filter_clusterSet_eq_internalClusters (T : UnrootedBinaryTree X) (a : X) :
    ((clusterSet T a).filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card) =
      internalClusters (Finset.univ.erase a) (clusterSet T a) := by
  rw [internalClusters]
  refine Finset.filter_congr fun C hC => and_congr_right fun _ => ?_
  have hsub := ((isBinaryHierarchy_clusterSet T a).2.1 C hC).2
  have hn := Finset.card_erase_of_mem (Finset.mem_univ a)
  rw [Finset.card_univ] at hn
  have hpos := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Finset.card_compl]
  constructor
  · rintro h rfl
    omega
  · intro hne
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    omega

-- Distinct non-trivial clusters seen from `a` give distinct splits.
private theorem injOn_mk_clusterSet (T : UnrootedBinaryTree X) (a : X) :
    Set.InjOn (fun C : Finset X => s(C, Cᶜ))
      (((clusterSet T a).filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card : Finset (Finset X)) :
        Set (Finset X)) := by
  intro C hC D hD h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hC hD
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exfalso
    have haC := notMem_of_mem_clusterSet T a hC.1
    have haD := notMem_of_mem_clusterSet T a hD.1
    rw [h1, Finset.mem_compl, not_not] at haC
    exact haD haC

/-- **Number of non-trivial splits.** An unrooted binary phylogenetic tree on a finite set of
$n$ taxa has exactly $n - 3$ non-trivial splits, where $n - 3$ is read as $0$ when $n < 3$; a
non-trivial split divides the taxa into the two sides of an edge, both with at least two taxa.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Definition 1, p. 5, where it is stated for $n \ge 6$; derived here for every $n$. -/
theorem card_nontrivialSplits (T : UnrootedBinaryTree X) :
    (nontrivialSplits T).card = Fintype.card X - 3 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · rw [Finset.card_eq_zero.mpr]
    · simp
    rw [nontrivialSplits, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
    intro A _ h
    have := four_le_card h
    simp at this
  rw [nontrivialSplits_eq_image_clusterSet T a, Finset.card_image_of_injOn]
  · by_cases hn : 3 ≤ Fintype.card X
    · rw [filter_clusterSet_eq_internalClusters]
      have := card_internalClusters_clusterSet_add_three T a hn
      omega
    · rw [Finset.card_eq_zero.mpr]
      · omega
      rw [Finset.filter_eq_empty_iff]
      intro C _ h
      have := four_le_card h
      omega
  · exact injOn_mk_clusterSet T a

-- The split size sequence lists one size per non-trivial split.
theorem length_splitSizeSeq (T : UnrootedBinaryTree X) :
    (splitSizeSeq T).length = Fintype.card X - 3 := by
  rw [splitSizeSeq, Multiset.length_sort, Multiset.card_map, Finset.card_val,
    card_nontrivialSplits]

-- The split size sequence read off the non-trivial clusters seen from any leaf `a`.
theorem splitSizeSeq_eq_sort_clusterSet (T : UnrootedBinaryTree X) (a : X) :
    splitSizeSeq T = Multiset.sort
      (((clusterSet T a).filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card).val.map
        fun C => min C.card Cᶜ.card) (· ≤ ·) := by
  rw [splitSizeSeq, nontrivialSplits_eq_image_clusterSet T a,
    Finset.image_val_of_injOn (injOn_mk_clusterSet T a), Multiset.map_map]
  rfl

-- The split size sequence is sorted.
theorem pairwise_splitSizeSeq (T : UnrootedBinaryTree X) :
    (splitSizeSeq T).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort ((nontrivialSplits T).val.map splitSize) (· ≤ ·)

-- The sizes of the non-trivial splits are the terms of the split size sequence.
theorem mem_splitSizeSeq_iff {T : UnrootedBinaryTree X} {k : ℕ} :
    k ∈ splitSizeSeq T ↔ ∃ σ ∈ nontrivialSplits T, splitSize σ = k := by
  rw [splitSizeSeq, Multiset.mem_sort, Multiset.mem_map]
  rfl

-- Every term of a split size sequence lies in `{2, …, ⌊n/2⌋}`.
theorem mem_splitSizeSeq {T : UnrootedBinaryTree X} {k : ℕ} (hk : k ∈ splitSizeSeq T) :
    2 ≤ k ∧ k ≤ Fintype.card X / 2 := by
  obtain ⟨σ, hσ, rfl⟩ := mem_splitSizeSeq_iff.mp hk
  simp only [nontrivialSplits, Finset.mem_image, Finset.mem_filter] at hσ
  obtain ⟨A, ⟨-, h1, h2⟩, rfl⟩ := hσ
  have := Finset.card_compl A
  have := Finset.card_le_univ A
  simp only [splitSize_mk]
  omega

-- `Φ_f(T)` is the sum of `f` over the split size sequence.
theorem splitFunctional_eq_sum (f : ℕ → ℝ) (T : UnrootedBinaryTree X) :
    splitFunctional f T = ((splitSizeSeq T).map f).sum := by
  have h := congrArg (fun m : Multiset ℕ => (m.map f).sum)
    (Multiset.sort_eq ((nontrivialSplits T).val.map splitSize) (· ≤ ·))
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_map] at h
  rw [splitFunctional, splitSizeSeq, h, Finset.sum_eq_multiset_sum, Function.comp_def]

-- Isomorphic trees have the same non-trivial splits.
theorem nontrivialSplits_congr {T T' : UnrootedBinaryTree X} (h : T.Iso T') :
    nontrivialSplits T = nontrivialSplits T' := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · have hempty : ∀ U : UnrootedBinaryTree X, nontrivialSplits U = ∅ := by
      intro U
      rw [nontrivialSplits, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      intro A _ hA
      have := four_le_card hA
      simp at this
    rw [hempty, hempty]
  · rw [nontrivialSplits_eq_image_clusterSet T a, nontrivialSplits_eq_image_clusterSet T' a,
      clusterSet_eq_of_iso h a]

-- `Φ_f` takes the same value on isomorphic trees.
theorem splitFunctional_congr (f : ℕ → ℝ) {T T' : UnrootedBinaryTree X} (h : T.Iso T') :
    splitFunctional f T = splitFunctional f T' := by
  rw [splitFunctional, splitFunctional, nontrivialSplits_congr h]

-- Isomorphic trees have the same split size sequence.
theorem splitSizeSeq_congr {T T' : UnrootedBinaryTree X} (h : T.Iso T') :
    splitSizeSeq T = splitSizeSeq T' := by
  rw [splitSizeSeq, splitSizeSeq, nontrivialSplits_congr h]

/-! ### Dominance and split-size functionals -/

-- Comparing two lists term by term, inside a set on which `f` is non-decreasing, compares the
-- sums of the values of `f`.
private theorem sum_map_le_sum_map {S : Set ℕ} {f : ℕ → ℝ} (hf : MonotoneOn f S)
    {l l' : List ℕ} (h : List.Forall₂ (· ≤ ·) l l') (hl : ∀ k ∈ l, k ∈ S)
    (hl' : ∀ k ∈ l', k ∈ S) : (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.mp h
  refine List.Forall₂.sum_le_sum (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_iff_zip.mpr ⟨hlen, fun {a b} hab => ?_⟩)))
  exact hf (hl a (List.of_mem_zip hab).1) (hl' b (List.of_mem_zip hab).2) (hzip hab)

-- Two sorted lists of the same length, the second with at least as many terms `≥ j` as the first
-- for every `j`, compare term by term.
private theorem forall₂_le_of_countP_le {l l' : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hl' : l'.Pairwise (· ≤ ·)) (hlen : l.length = l'.length)
    (hc : ∀ j, (l.countP fun k => j ≤ k) ≤ l'.countP fun k => j ≤ k) :
    List.Forall₂ (· ≤ ·) l l' := by
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun i h₁ h₂ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  -- `j = l[i]`; every term of `l` from index `i` on is at least `j`
  have hdrop : ∀ a ∈ l.drop i, l.get ⟨i, h₁⟩ ≤ a := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_drop]
    simpa using hl.rel_get_of_le (a := ⟨i, h₁⟩) (b := ⟨i + k, by simp at hk; omega⟩)
      (by simp [Fin.le_def])
  -- every term of `l'` up to index `i` is below `j`
  have htake : ∀ a ∈ l'.take (i + 1), a < l.get ⟨i, h₁⟩ := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_take]
    have := hl'.rel_get_of_le (a := ⟨k, by simp at hk; omega⟩) (b := ⟨i, h₂⟩)
      (by simp only [Fin.le_def]; simp at hk; omega)
    simp only [List.get_eq_getElem] at this hlt ⊢
    omega
  obtain ⟨j, hj⟩ : ∃ j, l.get ⟨i, h₁⟩ = j := ⟨_, rfl⟩
  rw [hj] at hdrop htake
  have c1 : (l.drop i).length ≤ l.countP fun k => j ≤ k := by
    have e : (l.drop i).countP (fun k => j ≤ k) = (l.drop i).length :=
      List.countP_eq_length.mpr fun a ha => by simpa using hdrop a ha
    have := congrArg (List.countP fun k => j ≤ k) (List.take_append_drop i l)
    rw [List.countP_append, e] at this
    omega
  have c2 : (l'.countP fun k => j ≤ k) ≤ (l'.drop (i + 1)).length := by
    have e : (l'.take (i + 1)).countP (fun k => j ≤ k) = 0 :=
      List.countP_eq_zero.mpr fun a ha => by simpa using htake a ha
    have := congrArg (List.countP fun k => j ≤ k) (List.take_append_drop (i + 1) l')
    rw [List.countP_append, e, zero_add] at this
    rw [← this]
    exact List.countP_le_length
  have := hc j
  simp only [List.length_drop] at c1 c2
  omega

/-- **Dominance of split size sequences and split-size functionals** (Fischer and Liebscher,
Theorem 2). For an unrooted binary phylogenetic tree $T$ on a finite set $X$ of $n$ taxa, let
$s(T)$ list in increasing order the sizes $\min(|A|, |X \setminus A|)$ of its non-trivial splits
$A \mid (X \setminus A)$, the divisions of $X$ into the two sides of an edge with both sides of at
least two taxa, and for $f : \mathbb{N} \to \mathbb{R}$ let $\Phi_f(T)$ be the sum of the values
of $f$ at these sizes. For two such trees $T$ and $T'$, the sequences $s(T)$ and $s(T')$ have the
same length with $s(T)_i \le s(T')_i$ for every $i$ (written $T \prec T'$) if and only if
$\Phi_f(T) \le \Phi_f(T')$ for every $f$ that is non-negative and non-decreasing on
$\{2, \dots, \lfloor n/2 \rfloor\}$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Theorem 2, p. 6, which is stated there for $n \ge 6$ and
$f : \{2, \dots, \lfloor n/2 \rfloor\} \to \mathbb{R}_{\ge 0}$; derived here for every $n$. -/
theorem moreBalanced_iff_splitFunctional_le (T T' : UnrootedBinaryTree X) :
    MoreBalanced T T' ↔ ∀ f : ℕ → ℝ, (∀ k ∈ Set.Icc 2 (Fintype.card X / 2), 0 ≤ f k) →
      MonotoneOn f (Set.Icc 2 (Fintype.card X / 2)) →
        splitFunctional f T ≤ splitFunctional f T' := by
  -- as in the source: compare term by term, and count the terms `≥ j` with threshold functions
  constructor
  · intro h f _ hf
    rw [splitFunctional_eq_sum, splitFunctional_eq_sum]
    exact sum_map_le_sum_map hf h (fun k hk => Set.mem_Icc.mpr (mem_splitSizeSeq hk))
      fun k hk => Set.mem_Icc.mpr (mem_splitSizeSeq hk)
  · intro h
    refine forall₂_le_of_countP_le (pairwise_splitSizeSeq T) (pairwise_splitSizeSeq T')
      (by rw [length_splitSizeSeq, length_splitSizeSeq]) fun j => ?_
    have key : ∀ l : List ℕ,
        (l.map fun k => if j ≤ k then (1 : ℝ) else 0).sum = (l.countP fun k => j ≤ k : ℕ) := by
      intro l
      rw [List.sum_map_ite, List.countP_eq_length_filter]
      simp
    have := h (fun k => if j ≤ k then 1 else 0) (fun k _ => by split_ifs <;> norm_num)
      (fun a _ b _ hab => by
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · norm_num
        · exact le_rfl)
    rw [splitFunctional_eq_sum, splitFunctional_eq_sum, key, key] at this
    exact_mod_cast this

/-! ### The caterpillar sequence bounds every split size sequence -/

-- A laminar family of subsets of `S`, each with at least `j ≥ 2` elements and leaving at least
-- `k ≤ j - 1` elements of `S` out, has at most `|S| + 1 - j - k` members.
private theorem card_le_of_laminar {α : Type*} [DecidableEq α] {j : ℕ} (hj : 2 ≤ j) :
    ∀ (F : Finset (Finset α)) (S : Finset α) (k : ℕ), k + 1 ≤ j →
      (∀ C ∈ F, C ⊆ S ∧ j ≤ C.card ∧ k ≤ (S \ C).card) →
      (∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) →
      F = ∅ ∨ F.card + j + k ≤ S.card + 1 := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro S k hk hmem hlam
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact Or.inl hF
  right
  obtain ⟨M, hM, hMmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hMS, hMj, hMk⟩ := hmem M hM
  have hSM := Finset.card_sdiff_add_card_eq_card hMS
  by_cases hall : ∀ C ∈ F, C ⊆ M
  · -- every member lies in `M`: the others form a laminar family on `M` leaving out a point
    have hsub : ∀ C ∈ F.erase M, C ⊆ M ∧ j ≤ C.card ∧ 1 ≤ (M \ C).card := by
      intro C hC
      obtain ⟨hCne, hCF⟩ := Finset.mem_erase.mp hC
      refine ⟨hall C hCF, (hmem C hCF).2.1, Finset.card_pos.mpr ?_⟩
      rw [Finset.sdiff_nonempty]
      intro h
      exact hCne (Finset.Subset.antisymm (hall C hCF) h)
    have hcard := Finset.card_erase_add_one hM
    rcases ih (F.erase M) (Finset.erase_ssubset hM) M 1 (by omega) hsub
        (fun C hC D hD => hlam C (Finset.mem_of_mem_erase hC) D (Finset.mem_of_mem_erase hD))
      with h | h
    · rw [h, Finset.card_empty] at hcard
      omega
    · omega
  · -- some member is not inside `M`, hence disjoint from it: split the family at `M`
    push Not at hall
    obtain ⟨C₀, hC₀, hC₀M⟩ := hall
    have hdisj : ∀ C ∈ F, ¬ C ⊆ M → Disjoint C M := by
      intro C hC hCM
      rcases hlam C hC M hM with h | h | h
      · exact absurd h hCM
      · exact absurd ((Finset.eq_of_subset_of_card_le h (hMmax C hC)).symm ▸ subset_refl M) hCM
      · exact h
    have h₁ := ih (F.filter (· ⊆ M))
      (Finset.filter_ssubset.mpr ⟨C₀, hC₀, hC₀M⟩) M 0 (by omega)
      (fun C hC => ⟨(Finset.mem_filter.mp hC).2, (hmem C (Finset.mem_filter.mp hC).1).2.1,
        Nat.zero_le _⟩)
      (fun C hC D hD => hlam C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1)
    have h₂ := ih (F.filter fun C => ¬ C ⊆ M)
      (Finset.filter_ssubset.mpr ⟨M, hM, fun h => h (subset_refl M)⟩) (S \ M) 0 (by omega)
      (fun C hC => by
        obtain ⟨hCF, hCM⟩ := Finset.mem_filter.mp hC
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨(hmem C hCF).1 hx, fun hxM => ?_⟩,
          (hmem C hCF).2.1, Nat.zero_le _⟩
        exact Finset.disjoint_left.mp (hdisj C hCF hCM) hx hxM)
      (fun C hC D hD => hlam C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1)
    have hcard := Finset.card_filter_add_card_filter_not (s := F) (fun C => C ⊆ M)
    have hne₁ : (F.filter (· ⊆ M)) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨M, Finset.mem_filter.mpr ⟨hM, subset_refl M⟩⟩
    have hne₂ : (F.filter fun C => ¬ C ⊆ M) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨C₀, Finset.mem_filter.mpr ⟨hC₀, hC₀M⟩⟩
    rcases h₁ with h₁ | h₁
    · exact absurd h₁ hne₁
    rcases h₂ with h₂ | h₂
    · exact absurd h₂ hne₂
    omega

-- At most `n + 1 - 2 j` non-trivial splits have size at least `j ≥ 2`.
private theorem countP_splitSizeSeq_le (T : UnrootedBinaryTree X) {j : ℕ} (hj : 2 ≤ j) :
    (splitSizeSeq T).countP (fun k => j ≤ k) ≤ Fintype.card X + 1 - 2 * j := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · have := length_splitSizeSeq T
    simp only [Fintype.card_eq_zero, Nat.zero_sub] at this
    rw [List.length_eq_zero_iff.mp this]
    simp
  rw [splitSizeSeq_eq_sort_clusterSet T a, ← Multiset.coe_countP, Multiset.sort_eq,
    Multiset.countP_map, ← Finset.filter_val, Finset.card_val, Finset.filter_filter]
  have hH := isBinaryHierarchy_clusterSet T a
  have key := card_le_of_laminar hj
    ((clusterSet T a).filter fun C => (2 ≤ C.card ∧ 2 ≤ Cᶜ.card) ∧ j ≤ min C.card Cᶜ.card)
    (Finset.univ.erase a) (j - 1) (by omega) (fun C hC => ?_) (fun C hC D hD => ?_)
  · have hn : (Finset.univ.erase a).card + 1 = Fintype.card X := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      have := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    rcases key with h | h
    · rw [h, Finset.card_empty]
      exact Nat.zero_le _
    · omega
  · obtain ⟨hC, -, hjC⟩ := Finset.mem_filter.mp hC
    have hsub := (hH.2.1 C hC).2
    have hcompl := Finset.card_compl C
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hsd
    refine ⟨hsub, le_trans hjC (min_le_left _ _), ?_⟩
    have := le_trans hjC (min_le_right _ _)
    omega
  · exact hH.2.2.2.1 C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1

-- The caterpillar sequence of length `L` has `L + 4 - 2 j` terms at least `j ≥ 2`.
private theorem countP_caterpillarSeq (L : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    ((List.range L).map fun i => (i + 4) / 2).countP (fun k => j ≤ k) = L + 4 - 2 * j := by
  induction L with
  | zero => simp; omega
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih]
    simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
    split_ifs with h <;> simp at h <;> omega

-- The caterpillar sequence is sorted.
private theorem pairwise_caterpillarSeq (L : ℕ) :
    ((List.range L).map fun i => (i + 4) / 2).Pairwise (· ≤ ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)

/-- **The caterpillar sequence bounds every split size sequence** (Fischer and Liebscher,
Theorem 3). Let $T$ be an unrooted binary phylogenetic tree on a finite set $X$ of $n$ taxa, and
let $s(T)$ list in increasing order the sizes $\min(|A|, |X \setminus A|)$ of its non-trivial
splits $A \mid (X \setminus A)$, the divisions of $X$ into the two sides of an edge with both
sides of at least two taxa. Then $s(T)$ has $n - 3$ terms, where $n - 3$ is read as $0$ when
$n < 3$, and $s(T)_i \le \lfloor (i + 3)/2 \rfloor$ for $i = 1, \dots, n - 3$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Theorem 3, p. 7, where, for $n \ge 6$, the sequence $\lfloor (i + 3)/2 \rfloor$ is
shown to be the only maximal split size sequence and the split size sequence of the caterpillars;
derived here for every $n$. -/
theorem forall₂_splitSizeSeq_le_caterpillar (T : UnrootedBinaryTree X) :
    List.Forall₂ (· ≤ ·) (splitSizeSeq T)
      ((List.range (Fintype.card X - 3)).map fun i => (i + 4) / 2) := by
  -- seen from a leaf, the non-trivial clusters with at least `j ≥ 2` taxa on each side form a
  -- laminar family, so there are at most `n + 1 - 2 j` of them: the caterpillar sequence's count
  refine forall₂_le_of_countP_le (pairwise_splitSizeSeq T) (pairwise_caterpillarSeq _)
    (by rw [length_splitSizeSeq, List.length_map, List.length_range]) fun j => ?_
  have hlen := length_splitSizeSeq T
  have hle : (splitSizeSeq T).countP (fun k => j ≤ k) ≤ (splitSizeSeq T).length :=
    List.countP_le_length
  by_cases hj : 2 ≤ j
  · rw [countP_caterpillarSeq _ hj]
    have := countP_splitSizeSeq_le T hj
    omega
  · have hcat : ((List.range (Fintype.card X - 3)).map fun i => (i + 4) / 2).countP
        (fun k => j ≤ k) = Fintype.card X - 3 := by
      rw [List.countP_eq_length.mpr, List.length_map, List.length_range]
      intro k hk
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
      simp only [decide_eq_true_eq]
      omega
    omega

/-! ### The split size sequence of a caterpillar -/

-- In a tree, a vertex has at most one neighbour closer to a given vertex `s`. The statement is
-- that of the private `parent_unique` of `UnrootedBinaryTreeCount.lean`; the proof differs.
private theorem eq_of_adj_of_dist_add_one {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {s v p₁ p₂ : V} (h₁ : G.Adj p₁ v) (h₂ : G.Adj p₂ v) (hd₁ : G.dist s p₁ + 1 = G.dist s v)
    (hd₂ : G.dist s p₂ + 1 = G.dist s v) : p₁ = p₂ := by
  -- a step from `v` to such a neighbour `p` starts a shortest path from `v` to `s`, and the path
  -- from `v` to `s` is unique
  have first : ∀ p, G.Adj p v → G.dist s p + 1 = G.dist s v →
      ∃ q : G.Path v s, q.1.snd = p := by
    intro p hp hd
    obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist p s
    have hlen : (SimpleGraph.Walk.cons hp.symm r).length = G.dist v s := by
      rw [SimpleGraph.Walk.length_cons, hr, SimpleGraph.dist_comm (u := p),
        SimpleGraph.dist_comm (u := v), hd]
    exact ⟨⟨_, SimpleGraph.Walk.isPath_of_length_eq_dist _ hlen⟩, by simp⟩
  obtain ⟨q₁, hq₁⟩ := first p₁ h₁ hd₁
  obtain ⟨q₂, hq₂⟩ := first p₂ h₂ hd₂
  rw [← hq₁, ← hq₂, (hG.isAcyclic.subsingleton_path v s).elim q₁ q₂]

open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
  Cslib.Bioinformatics.Phylogenetics.TreeBridge in
-- Seen from a leaf `a`, the cluster of the leaf of another taxon `z` is `{z}`: it is the side of
-- the pendant edge at that leaf.
private theorem cluster_label_of_ne (T : UnrootedBinaryTree X) {a z : X} (hz : z ≠ a) :
    cluster T a (T.label z) = {z} := by
  have hne : (T.label z : T.V) ≠ T.label a := fun h => hz (T.label.injective (Subtype.ext h))
  obtain ⟨p, hvp, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hne
  rw [cluster_eq_edgeSide T a hvp.symm hd.symm, edgeSide_eq_side T hvp.symm,
    side_leaf (isBinaryPhylogeneticTree_of_unrooted T) hvp]

-- For a caterpillar with end leaves `x` and `y`, every cluster seen from `x` with at least two
-- taxa contains `y`.
private theorem mem_cluster_of_isCaterpillar (T : UnrootedBinaryTree X) {x y : X} (hxy : x ≠ y)
    (hcat : ∀ v : T.V,
      T.G.dist (T.label x) v + T.G.dist v (T.label y) = T.G.dist (T.label x) (T.label y) ∨
        ∃ u : T.V, T.G.dist (T.label x) u + T.G.dist u (T.label y) =
          T.G.dist (T.label x) (T.label y) ∧ T.G.Adj u v)
    {v : T.V} (h2 : 2 ≤ (cluster T x v).card) : y ∈ cluster T x v := by
  classical
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hxy.symm, ?_⟩
  by_contra hv
  set L := T.G.dist (T.label x) (T.label y)
  have hG := T.isTree
  -- distances to the two end leaves change by one along an edge
  have hstep : ∀ {w w' : T.V}, T.G.Adj w w' →
      (T.G.dist (T.label x) w' = T.G.dist (T.label x) w + 1 ∨
        T.G.dist (T.label x) w = T.G.dist (T.label x) w' + 1) ∧
      (T.G.dist w' (T.label y) = T.G.dist w (T.label y) + 1 ∨
        T.G.dist w (T.label y) = T.G.dist w' (T.label y) + 1) := by
    intro w w' h
    refine ⟨hG.dist_eq_dist_add_one_of_adj _ h.symm, ?_⟩
    rw [SimpleGraph.dist_comm (u := w'), SimpleGraph.dist_comm (u := w)]
    exact hG.dist_eq_dist_add_one_of_adj _ h.symm
  have htri : ∀ w : T.V, L ≤ T.G.dist (T.label x) w + T.G.dist w (T.label y) := fun w =>
    hG.connected.dist_triangle
  rcases hcat v with hon | ⟨u, hu, huv⟩
  · exact hv hon
  -- `v` is one step off the path, at `u`
  obtain ⟨hx1, hy1⟩ := hstep huv
  have hvx : T.G.dist (T.label x) v = T.G.dist (T.label x) u + 1 := by
    have := htri v; omega
  have hvy : T.G.dist v (T.label y) = T.G.dist u (T.label y) + 1 := by
    have := htri v; omega
  by_cases hleaf : T.G.degree v = 1
  · -- a leaf off the path: its cluster is a singleton
    set z := T.label.symm ⟨v, hleaf⟩ with hzdef
    have hvz : v = T.label z := by simp [hzdef]
    by_cases hzx : z = x
    · rw [hvz, hzx, SimpleGraph.dist_self, zero_add] at hv
      exact hv rfl
    · rw [hvz, cluster_label_of_ne T hzx, Finset.card_singleton] at h2
      omega
  · -- an internal vertex off the path has a neighbour two steps off the path
    have hdeg : (T.G.neighborFinset v).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact T.degree_eq_three v hleaf
    have huN : u ∈ T.G.neighborFinset v := (T.G.mem_neighborFinset v u).mpr huv.symm
    obtain ⟨z, hz⟩ : ((T.G.neighborFinset v).erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem huN, hdeg]
      omega
    obtain ⟨hzu, hzN⟩ := Finset.mem_erase.mp hz
    have hvz : T.G.Adj v z := (T.G.mem_neighborFinset v z).mp hzN
    obtain ⟨hx2, hy2⟩ := hstep hvz
    have hzx : T.G.dist (T.label x) z = T.G.dist (T.label x) v + 1 := by
      rcases hx2 with h | h
      · exact h
      · exact absurd (eq_of_adj_of_dist_add_one hG hvz.symm huv (h.symm) hvx.symm) hzu
    have hzy : T.G.dist z (T.label y) = T.G.dist v (T.label y) + 1 := by
      rcases hy2 with h | h
      · exact h
      · rw [SimpleGraph.dist_comm (u := v), SimpleGraph.dist_comm (u := z)] at h
        rw [SimpleGraph.dist_comm (u := v), SimpleGraph.dist_comm (u := u)] at hvy
        exact absurd (eq_of_adj_of_dist_add_one hG hvz.symm huv h.symm hvy.symm) hzu
    rcases hcat z with hon | ⟨u', hu', hu'z⟩
    · omega
    · obtain ⟨hx3, hy3⟩ := hstep hu'z
      omega

/-- **The split size sequence of a caterpillar** (Fischer and Liebscher, §4 and Theorem 3). Let
$T$ be a caterpillar on a finite set $X$ of $n$ taxa: an unrooted binary phylogenetic tree with
two leaves such that every vertex lies on the path between them or is adjacent to a vertex of
that path. Let $s(T)$ list in increasing order the sizes $\min(|A|, |X \setminus A|)$ of the
non-trivial splits $A \mid (X \setminus A)$ of $T$, the divisions of $X$ into the two sides of
an edge with both sides of at least two taxa. Then $s(T)$ has $n - 3$ terms, where $n - 3$ is
read as $0$ when $n < 3$, and $s(T)_i = \lfloor (i + 3)/2 \rfloor$ for $i = 1, \dots, n - 3$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), §4, p. 5, and Theorem 3, p. 7, where it is stated for $n \ge 6$; derived here for
every $n$. -/
theorem splitSizeSeq_of_isCaterpillar (T : UnrootedBinaryTree X) (hT : IsCaterpillar T) :
    splitSizeSeq T = (List.range (Fintype.card X - 3)).map fun i => (i + 4) / 2 := by
  obtain ⟨x, y, hxy, hcat⟩ := hT
  set n := Fintype.card X with hn
  set F := (clusterSet T x).filter fun C => 2 ≤ C.card ∧ 2 ≤ Cᶜ.card with hF
  have hH := isBinaryHierarchy_clusterSet T x
  -- the non-trivial clusters seen from `x` all contain `y`, so they form a chain
  have hy : ∀ C ∈ F, y ∈ C := by
    intro C hC
    obtain ⟨hCmem, h2, -⟩ := Finset.mem_filter.mp hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hCmem
    exact mem_cluster_of_isCaterpillar T hxy hcat h2
  have hchain : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C := by
    intro C hC D hD
    rcases hH.2.2.2.1 C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hy D hD) (Finset.disjoint_left.mp h (hy C hC))
  have hinj : Set.InjOn Finset.card (F : Set (Finset X)) := by
    intro C hC D hD h
    rcases hchain C hC D hD with h' | h'
    · exact Finset.eq_of_subset_of_card_le h' h.ge
    · exact (Finset.eq_of_subset_of_card_le h' h.le).symm
  -- the sizes of the non-trivial clusters are `2, …, n - 2`, one each
  have hsizes : ∀ C ∈ F, 2 ≤ C.card ∧ C.card + 2 ≤ n := by
    intro C hC
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hC
    have := Finset.card_compl C
    have := Finset.card_le_univ C
    omega
  have hcount : ∀ j, (splitSizeSeq T).countP (fun k => j ≤ k) =
      ((F.image Finset.card).filter fun k => j ≤ min k (n - k)).card := by
    intro j
    rw [splitSizeSeq_eq_sort_clusterSet T x, ← Multiset.coe_countP, Multiset.sort_eq,
      Multiset.countP_map, ← Finset.filter_val, Finset.card_val, Finset.filter_image,
      Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    congr 1
    refine Finset.filter_congr fun C _ => ?_
    rw [Finset.card_compl]
  -- compare the term counts with those of the caterpillar sequence
  have hle := forall₂_splitSizeSeq_le_caterpillar T
  have hge : List.Forall₂ (· ≤ ·) ((List.range (n - 3)).map fun i => (i + 4) / 2)
      (splitSizeSeq T) := by
    refine forall₂_le_of_countP_le (pairwise_caterpillarSeq _) (pairwise_splitSizeSeq T)
      (by rw [length_splitSizeSeq, List.length_map, List.length_range]) fun j => ?_
    by_cases h3 : 3 ≤ n
    · have hFcard : F.card + 3 = n := by
        rw [hF, filter_clusterSet_eq_internalClusters]
        exact card_internalClusters_clusterSet_add_three T x h3
      have himage : F.image Finset.card = Finset.Icc 2 (n - 2) := by
        refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hk
          have := hsizes C hC
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
          omega
      by_cases hj : 2 ≤ j
      · rw [countP_caterpillarSeq _ hj, hcount j, himage]
        have hfilter : ((Finset.Icc 2 (n - 2)).filter fun k => j ≤ min k (n - k)) =
            Finset.Icc j (n - j) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
          omega
        rw [hfilter, Nat.card_Icc]
        omega
      · have hcat : ((List.range (n - 3)).map fun i => (i + 4) / 2).countP
            (fun k => j ≤ k) ≤ n - 3 := by
          have := List.countP_le_length (p := fun k => decide (j ≤ k))
            (l := (List.range (n - 3)).map fun i => (i + 4) / 2)
          simpa using this
        have hall : (splitSizeSeq T).countP (fun k => j ≤ k) = (splitSizeSeq T).length :=
          List.countP_eq_length.mpr fun k hk => by
            have := (mem_splitSizeSeq hk).1
            simp only [decide_eq_true_eq]
            omega
        rw [hall, length_splitSizeSeq]
        exact hcat
    · have : n - 3 = 0 := by omega
      simp [this]
  rw [← List.forall₂_eq_eq_eq]
  exact hle.mp (fun _ _ h₁ h₂ => le_antisymm h₁ h₂) hge.flip

/-- **Caterpillars maximize non-decreasing split-size functionals** (Fischer and Liebscher,
Theorem 1). Let $X$ be a finite set of $n$ taxa, let $T_c$ be a caterpillar on $X$ (an unrooted
binary phylogenetic tree with two leaves such that every vertex lies on the path between them or
is adjacent to a vertex of that path), and let $T$ be any unrooted binary phylogenetic tree on
$X$. Let $f : \mathbb{N} \to \mathbb{R}$ be non-decreasing on
$\{2, \dots, \lfloor n/2 \rfloor\}$, and for a tree let $\Phi_f$ be the sum of the values of
$f$ at the sizes $\min(|A|, |X \setminus A|)$ of its non-trivial splits $A \mid (X \setminus A)$,
the divisions of $X$ into the two sides of an edge with both sides of at least two taxa. Then
$\Phi_f(T) \le \Phi_f(T_c)$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Theorem 1, p. 3, which is stated there for $n \ge 6$,
$f : \{2, \dots, \lfloor n/2 \rfloor\} \to \mathbb{R}_{\ge 0}$ and every unrooted phylogenetic
tree $T$; derived here for binary trees and every $n$. -/
theorem splitFunctional_le_of_isCaterpillar {T Tc : UnrootedBinaryTree X} (hc : IsCaterpillar Tc)
    {f : ℕ → ℝ} (hf : MonotoneOn f (Set.Icc 2 (Fintype.card X / 2))) :
    splitFunctional f T ≤ splitFunctional f Tc := by
  have h := forall₂_splitSizeSeq_le_caterpillar T
  rw [← splitSizeSeq_of_isCaterpillar Tc hc] at h
  rw [splitFunctional_eq_sum, splitFunctional_eq_sum]
  exact sum_map_le_sum_map hf h (fun k hk => Set.mem_Icc.mpr (mem_splitSizeSeq hk))
    fun k hk => Set.mem_Icc.mpr (mem_splitSizeSeq hk)

/-! ### The largest split size -/

open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
  Cslib.Bioinformatics.Phylogenetics.TreeBridge in
-- If every non-trivial split of `T` has size at most `t ≥ 2` and the side of `v` of the edge
-- `p – v` has `n - t ≥ 2` taxa, then `n ≤ 3 t`: the two other edges at `v` cut that side into
-- two parts of at most `t` taxa each.
private theorem card_le_three_mul_of_side (T : UnrootedBinaryTree X) {t : ℕ}
    (hmax : ∀ σ ∈ nontrivialSplits T, splitSize σ ≤ t) (ht : 2 ≤ t) {p v : T.V}
    (hpv : T.G.Adj p v)
    (hB : (edgeSide T p v).card + t = Fintype.card X) (h2 : 2 ≤ (edgeSide T p v).card) :
    Fintype.card X ≤ 3 * t := by
  have hT := isBinaryPhylogeneticTree_of_unrooted T
  set ι : X → T.V := fun x => (T.label x : T.V)
  rw [edgeSide_eq_side T hpv] at hB h2
  -- the end vertex `v` is not a leaf, since the side has at least two taxa
  have hv : v ∉ Set.range ι := by
    rintro ⟨x, rfl⟩
    rw [side_leaf hT hpv.symm, Finset.card_singleton] at h2
    omega
  obtain ⟨c, e, hvc, hve, -, -, -, hdisj, hunion⟩ := side_eq_union hT hv hpv.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj] at hB
  have hc1 := (side_nonempty hT hvc.symm).card_pos
  have he1 := (side_nonempty hT hve.symm).card_pos
  -- each part has at most `t` taxa
  have hpart : ∀ q, T.G.Adj v q → (side T.G ι q v).card + t < Fintype.card X →
      (side T.G ι q v).card ≤ t := by
    intro q hvq hlt
    by_contra hgt
    rw [not_le] at hgt
    rw [← edgeSide_eq_side T hvq] at hlt hgt
    have hcompl := Finset.card_compl (edgeSide T v q)
    have hσ : s(edgeSide T v q, (edgeSide T v q)ᶜ) ∈ nontrivialSplits T := by
      refine Finset.mem_image.mpr ⟨edgeSide T v q, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, q), Finset.mem_filter.mpr ⟨by simp, hvq⟩, rfl⟩
      · omega
      · omega
    have := hmax _ hσ
    rw [splitSize_mk] at this
    omega
  have := hpart c hvc (by omega)
  have := hpart e hve (by omega)
  omega

/-- **Bounds on the largest split size** (Fischer and Liebscher, Lemma 5). Let $T$ be an
unrooted binary phylogenetic tree on a finite set $X$ of $n \ge 4$ taxa, and let $s(T)$ list in
increasing order the sizes $\min(|A|, |X \setminus A|)$ of its non-trivial splits
$A \mid (X \setminus A)$, the divisions of $X$ into the two sides of an edge with both sides of
at least two taxa. Then $s(T)$ is not empty, and its last term $t$, the largest size of a
non-trivial split of $T$, satisfies $\lceil n/3 \rceil \le t \le \lfloor n/2 \rfloor$, that
is, $n \le 3t$ and $t \le \lfloor n/2 \rfloor$.

Source: M. Fischer and V. Liebscher, *On the Balance of Unrooted Trees*, arXiv:1510.07882v1
(2015), Lemma 5, p. 13. -/
theorem exists_getLast_splitSizeSeq (T : UnrootedBinaryTree X) (hn : 4 ≤ Fintype.card X) :
    ∃ t, (splitSizeSeq T).getLast? = some t ∧ Fintype.card X ≤ 3 * t ∧
      t ≤ Fintype.card X / 2 := by
  have hne : splitSizeSeq T ≠ [] := by
    intro h
    have := length_splitSizeSeq T
    rw [h, List.length_nil] at this
    omega
  set t := (splitSizeSeq T).getLast hne with ht
  have htmem : t ∈ splitSizeSeq T := List.getLast_mem hne
  refine ⟨t, List.getLast?_eq_some_getLast hne, ?_, (mem_splitSizeSeq htmem).2⟩
  -- `t` bounds the size of every non-trivial split
  have hmax : ∀ σ ∈ nontrivialSplits T, splitSize σ ≤ t := fun σ hσ =>
    (pairwise_splitSizeSeq T).rel_getLast (mem_splitSizeSeq_iff.mpr ⟨σ, hσ, rfl⟩)
  -- a non-trivial split of size `t`, through the larger side of its edge
  obtain ⟨σ, hσ, hσt⟩ := mem_splitSizeSeq_iff.mp htmem
  simp only [nontrivialSplits, Finset.mem_image, Finset.mem_filter] at hσ
  obtain ⟨A, ⟨hA, h1, h2⟩, rfl⟩ := hσ
  simp only [edgeSplits, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists] at hA
  obtain ⟨p, v, hpv, rfl⟩ := hA
  rw [splitSize_mk] at hσt
  have hcompl := Finset.card_compl (edgeSide T p v)
  have hle := Finset.card_le_univ (edgeSide T p v)
  have ht2 := (mem_splitSizeSeq htmem).1
  by_cases hlarge : (edgeSide T p v)ᶜ.card ≤ (edgeSide T p v).card
  · rw [min_eq_right hlarge] at hσt
    exact card_le_three_mul_of_side T hmax ht2 hpv (by omega) h1
  · rw [min_eq_left (le_of_not_ge hlarge)] at hσt
    rw [compl_edgeSide T hpv] at h2 hcompl
    exact card_le_three_mul_of_side T hmax ht2 hpv.symm (by omega) h2

end Domains.Biology.Phylogenetics.UnrootedSplitBalance
