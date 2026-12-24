/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.LeftInversionVector
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# The tree realization number of a barcode

A *strict barcode* has one infinite bar $[b_0, \infty)$ and finite bars $[b_i, d_i)$,
$i = 1, \dots, n$, with births $b_0 < b_1 < \dots < b_n$ and pairwise distinct deaths
(`StrictBarcode`). Its *permutation type* sends the birth order of its finite bars to their death
order (`StrictBarcode.permType`), and the *index* of a finite bar counts the other bars containing
it, the infinite bar included (`StrictBarcode.index`).

* `StrictBarcode.index_eq_leftInversion`: the index of the $i$-th finite bar is the $i$-th left
  inversion count of the permutation type (`MetaMathlibExt.LeftInversionVector.leftInversion`);
  and the product of the indices is the product of the left inversion counts of the permutation
  type (`StrictBarcode.prod_index_eq_leftInversionProd`).
* Merge trees, given by the part below their root (`MergeTree`); generic merge trees
  (`MergeTree.IsGeneric`); the barcode of a merge tree by the elder rule (`MergeTree.elderBars`);
  and the tree realization number of a strict barcode, the number of isomorphism classes of
  generic merge trees with that barcode (`treeRealizationNumber`).
* The number of leaves of a merge tree (`MergeTree.numLeaves`) and the combinatorial equivalence
  of merge trees (`MergeTree.CombinatoriallyEquivalent`), which keeps the order of the leaf
  heights and the order of the internal-vertex heights.
* Unfolding equations for the definitions above, for use outside this module.

The permutation type sends the bar born $i$-th to its place in the death order, the convention of
Example 3.2 and of the identity $l(\sigma) = l(B)$ of Definition 3.1 (not read; unverified).

## References

* [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes and
  back again II: Combinatorial and probabilistic aspects of a topological inverse
  problem*][curry2021trees2] (not read; unverified)
-/

public section

namespace Domains.Biology.Phylogenetics.BarcodeRealization

open Finset MetaMathlibExt.LeftInversionVector

variable {n : ℕ}

/-! ### Strict barcodes -/

/-- **Strict barcode.** A barcode with one infinite bar $[b_0, \infty)$ and $n$ finite bars
$I_i = [b_i, d_i)$, $i = 1, \dots, n$, whose births are strictly increasing,
$b_0 < b_1 < \dots < b_n$, and whose deaths are pairwise distinct; each finite bar has
$b_i < d_i$. A death may equal a birth.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.18, p. 13) (not read; unverified)][curry2021trees2]. -/
structure StrictBarcode (n : ℕ) where
  /-- The births: `birth 0` of the infinite bar, `birth i.succ` of the finite bar `i`. -/
  birth : Fin (n + 1) → ℝ
  /-- The deaths of the finite bars. -/
  death : Fin n → ℝ
  /-- The births are strictly increasing. -/
  birth_strictMono : StrictMono birth
  /-- The deaths are pairwise distinct. -/
  death_injective : Function.Injective death
  /-- Each finite bar is born before it dies. -/
  birth_lt_death : ∀ i, birth i.succ < death i

namespace StrictBarcode

variable (B : StrictBarcode n)

/-- **Index of a bar of a strict barcode.** The index $\mu(I_j)$ of the finite bar
$I_j = [b_j, d_j)$ is the number of other bars of the barcode that contain it: the infinite bar,
which contains every finite bar, and the finite bars $[b_k, d_k)$, $k \ne j$, with $b_k \le b_j$
and $d_j \le d_k$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Proposition 2.20, p. 15) (not read; unverified)][curry2021trees2]. -/
noncomputable def index (j : Fin n) : ℕ :=
  1 + #{k | k ≠ j ∧ B.birth k.succ ≤ B.birth j.succ ∧ B.death j ≤ B.death k}

/-- **The index of a bar, unfolded**: $\mu(I_j)$ is $1$ plus the number of finite bars
$[b_k, d_k)$, $k \ne j$, with $b_k \le b_j$ and $d_j \le d_k$.

Source: derived here. -/
theorem index_def (j : Fin n) :
    B.index j = 1 + #{k | k ≠ j ∧ B.birth k.succ ≤ B.birth j.succ ∧ B.death j ≤ B.death k} := by
  unfold index; rfl

/-- **The infinite bar of a strict barcode contains every finite bar.**

Source: derived here. -/
theorem Ico_subset_Ici (j : Fin n) : Set.Ico (B.birth j.succ) (B.death j) ⊆ Set.Ici (B.birth 0) :=
  fun _ hx => (B.birth_strictMono.monotone (Fin.zero_le _)).trans hx.1

/-- **Containment of finite bars of a strict barcode**: $[b_j, d_j) \subseteq [b_k, d_k)$ if and
only if $b_k \le b_j$ and $d_j \le d_k$.

Source: corollary of Mathlib's `Set.Ico_subset_Ico_iff`, specialised to finite bars. -/
theorem Ico_subset_Ico_iff (j k : Fin n) :
    Set.Ico (B.birth j.succ) (B.death j) ⊆ Set.Ico (B.birth k.succ) (B.death k) ↔
      B.birth k.succ ≤ B.birth j.succ ∧ B.death j ≤ B.death k :=
  Set.Ico_subset_Ico_iff (B.birth_lt_death j)

/-- **Permutation type of a strict barcode.** The permutation $\sigma(B)$ of the finite bars that
sends the birth order to the death order: $\sigma(B)(i)$ is the rank of $d_i$ among the deaths,
counted from $0$, for the bars indexed by birth order. It is the inverse of the permutation that
sorts the deaths.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.23, p. 16) (not read; unverified)][curry2021trees2], with the convention of
Example 3.2 (pp. 19–20) (not read; unverified) and of the identity $l(\sigma) = l(B)$ of
Definition 3.1 (p. 19) (not read; unverified), under which the bar born $i$-th goes to its place
in the death order; the bracket formula of Definition 2.23 lists the inverse permutation
(not read; unverified). -/
noncomputable def permType : Equiv.Perm (Fin n) :=
  (Tuple.sort B.death).symm

-- Unfolds `StrictBarcode.permType`.
theorem permType_def : B.permType = (Tuple.sort B.death).symm := by
  unfold permType; rfl

/-- **The permutation type orders the bars as their deaths do.**

Source: derived here. -/
theorem permType_lt_iff {i j : Fin n} : B.permType i < B.permType j ↔ B.death i < B.death j := by
  have hmono : StrictMono (B.death ∘ Tuple.sort B.death) :=
    (Tuple.monotone_sort B.death).strictMono_of_injective
      (B.death_injective.comp (Tuple.sort B.death).injective)
  have hk (k : Fin n) : B.death k = (B.death ∘ Tuple.sort B.death) (B.permType k) := by
    simp [permType]
  rw [hk i, hk j, hmono.lt_iff_lt]

/-- **The index of a bar is its left inversion count**: $\mu(I_i) = l_i(\sigma(B))$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, p. 18, and Definition 3.1, p. 19) (not read; unverified)][curry2021trees2]. -/
theorem index_eq_leftInversion (i : Fin n) : B.index i = leftInversion B.permType i := by
  rw [index, leftInversion_eq_card_add_one, add_comm]
  congr 2
  ext k
  simp only [mem_filter, mem_univ, true_and, B.permType_lt_iff]
  constructor
  · rintro ⟨hne, hb, hd⟩
    have hki : k ≤ i := Fin.succ_le_succ_iff.mp (B.birth_strictMono.le_iff_le.mp hb)
    exact ⟨lt_of_le_of_ne hki hne, lt_of_le_of_ne hd fun h => hne (B.death_injective h.symm)⟩
  · rintro ⟨hki, hd⟩
    exact ⟨hki.ne, B.birth_strictMono.monotone (Fin.succ_le_succ_iff.mpr hki.le), hd.le⟩

/-- **The product of the indices is the product of the left inversion counts.** For a strict
barcode $B$, $\prod_{j=1}^n \mu(I_j) = \prod_{i=1}^n l_i(\sigma(B))$, with $\sigma(B)$ its
permutation type.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 3.1, pp. 18–20) (not read; unverified)][curry2021trees2]. -/
theorem prod_index_eq_leftInversionProd : ∏ j, B.index j = leftInversionProd B.permType := by
  rw [leftInversionProd_def]
  exact prod_congr rfl fun i _ => B.index_eq_leftInversion i

/-- **The finite bars of a strict barcode**, as a multiset of (birth, death) pairs.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.18, p. 13) (not read; unverified)][curry2021trees2]. -/
noncomputable def finiteBars : Multiset (ℝ × ℝ) :=
  (univ : Finset (Fin n)).val.map fun i => (B.birth i.succ, B.death i)

/-- **The finite bars of a strict barcode, unfolded**: the multiset of the pairs $(b_i, d_i)$,
$i = 1, \dots, n$.

Source: derived here. -/
theorem finiteBars_def :
    B.finiteBars = (univ : Finset (Fin n)).val.map fun i => (B.birth i.succ, B.death i) := by
  unfold finiteBars; rfl

end StrictBarcode

/-! ### Merge trees -/

/-- **Merge tree.** A merge tree is a finite rooted tree with a height function: the root has
height $\infty$ and a unique child, every other vertex is a leaf or has two children, and heights
do not increase from a vertex to its children. Here a merge tree is given by the part below its
root: a leaf at a real height, or an internal vertex at a real height with its two subtrees. This
type puts no condition on the heights; `MergeTree.IsGeneric` imposes the source's
(not read; unverified).

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definitions 2.1 and 2.2, pp. 6–7) (not read; unverified)][curry2021trees2]. -/
inductive MergeTree where
  /-- A leaf at height `h`. -/
  | leaf (h : ℝ)
  /-- An internal vertex at height `h` with subtrees `l` and `r`. -/
  | node (h : ℝ) (l r : MergeTree)

namespace MergeTree

/-- **The height of the top vertex of a merge tree**, the child of the root.

Source: derived here. -/
def top : MergeTree → ℝ
  | leaf h => h
  | node h _ _ => h

/-- **The heights of the vertices of a merge tree below the root.**

Source: derived here. -/
def heights : MergeTree → List ℝ
  | leaf h => [h]
  | node h l r => h :: (l.heights ++ r.heights)

/-- **Strictly decreasing heights in a merge tree**: each internal vertex is strictly higher than
its two children.

Source: derived here. -/
def Descending : MergeTree → Prop
  | leaf _ => True
  | node h l r => l.top < h ∧ r.top < h ∧ l.Descending ∧ r.Descending

/-- **Generic merge tree.** A tree given by the part below its root is a generic merge tree when
each internal vertex is strictly higher than its two children and all its heights are pairwise
distinct: heights do not increase towards the leaves, and a generic merge tree has an injective
height function.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.2, p. 7) (not read; unverified)][curry2021trees2]. -/
def IsGeneric (T : MergeTree) : Prop := T.Descending ∧ T.heights.Nodup

/-- **Isomorphism of merge trees.** Two merge trees are isomorphic when a graph isomorphism
between them preserves heights; on merge trees given by the part below the root, this is the
relation that matches leaves of equal heights and internal vertices of equal heights, either
keeping or exchanging their two subtrees.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.2, p. 7) (not read; unverified)][curry2021trees2]. -/
inductive Iso : MergeTree → MergeTree → Prop
  /-- Two leaves of equal height. -/
  | leaf (h : ℝ) : Iso (leaf h) (leaf h)
  /-- Internal vertices of equal height, with isomorphic subtrees in the same order. -/
  | node {h : ℝ} {l r l' r' : MergeTree} : Iso l l' → Iso r r' → Iso (node h l r) (node h l' r')
  /-- Internal vertices of equal height, with isomorphic subtrees exchanged. -/
  | swap {h : ℝ} {l r l' r' : MergeTree} : Iso l r' → Iso r l' → Iso (node h l r) (node h l' r')

/-- **Barcode of a merge tree, by the elder rule.** A tree given by the part below its root is sent
to a real number and a multiset of pairs of reals, by recursion: a leaf of height $h$ gives
$(h, \emptyset)$, and an internal vertex of height $h$ whose subtrees give $(b, M)$ and $(b', M')$
gives $(\min(b, b'), M + M' + \{(\max(b, b'), h)\})$. For a generic merge tree (`IsGeneric`) this
is its barcode by the elder rule: the number is the birth of the oldest branch, which gives the
infinite bar, and each pair $(b, h)$ is the finite bar $[b, h)$ of the younger of the two branches
meeting at an internal vertex of height $h$: that branch is born at a leaf of height $b$ and dies
at the merge at height $h$, while the elder branch survives.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Example 2.17, p. 13) (not read; unverified)][curry2021trees2]. -/
def elderBars : MergeTree → ℝ × Multiset (ℝ × ℝ)
  | leaf h => (h, 0)
  | node h l r =>
    (min l.elderBars.1 r.elderBars.1,
      l.elderBars.2 + r.elderBars.2 + {(max l.elderBars.1 r.elderBars.1, h)})

/-- **Merge trees realizing a strict barcode.** A merge tree realizes a strict barcode when it is
generic and its barcode by the elder rule is the barcode: its oldest branch is born at $b_0$, and
its finite bars are those of the barcode.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 2.3, p. 13) (not read; unverified)][curry2021trees2]. -/
def Realizes (T : MergeTree) (B : StrictBarcode n) : Prop :=
  T.IsGeneric ∧ T.elderBars.1 = B.birth 0 ∧ T.elderBars.2 = B.finiteBars

/-- **The number of leaves of a merge tree.**

Source: derived here. -/
def numLeaves : MergeTree → ℕ
  | leaf _ => 1
  | node _ l r => l.numLeaves + r.numLeaves

/-- **Changing the heights of a merge tree.** For maps $f$ and $g$ of the real line, the merge tree
obtained from a merge tree by replacing the height $h$ of each leaf with $f(h)$ and the height $h$
of each internal vertex with $g(h)$.

Source: derived here. -/
def mapHeights (f g : ℝ → ℝ) : MergeTree → MergeTree
  | leaf h => leaf (f h)
  | node h l r => node (g h) (l.mapHeights f g) (r.mapHeights f g)

/-- **Combinatorial equivalence of merge trees.** Two merge trees, given by the parts below their
roots, are combinatorially equivalent when, for some strictly increasing maps $f$ and $g$ of the
real line, the second is isomorphic to the first with each leaf height $h$ replaced by $f(h)$ and
each internal-vertex height $h$ replaced by $g(h)$: an isomorphism of the trees that keeps the order
of the leaf heights and, separately, the order of the internal-vertex heights.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 2.6, pp. 7–9) (not read; unverified)][curry2021trees2], here through strictly
increasing maps of the leaf heights and of the internal-vertex heights. -/
def CombinatoriallyEquivalent (T T' : MergeTree) : Prop :=
  ∃ f g : ℝ → ℝ, StrictMono f ∧ StrictMono g ∧ Iso (T.mapHeights f g) T'

/-! #### Unfolding equations -/

/-- **The top height of a leaf** is its height.

Source: derived here. -/
theorem top_leaf (h : ℝ) : (leaf h).top = h := by
  unfold top; rfl

/-- **The top height of a tree with an internal top vertex** is the height of that vertex.

Source: derived here. -/
theorem top_node (h : ℝ) (l r : MergeTree) : (node h l r).top = h := by
  unfold top; rfl

/-- **The heights of a leaf**: the one-element list of its height.

Source: derived here. -/
theorem heights_leaf (h : ℝ) : (leaf h).heights = [h] := by
  unfold heights; rfl

/-- **The heights of a tree with an internal top vertex**: the height of that vertex followed by
the heights of its left and right subtrees.

Source: derived here. -/
theorem heights_node (h : ℝ) (l r : MergeTree) :
    (node h l r).heights = h :: (l.heights ++ r.heights) := by
  rw [heights]

/-- **A leaf has strictly decreasing heights.**

Source: derived here. -/
theorem descending_leaf (h : ℝ) : (leaf h).Descending := by
  unfold Descending; trivial

/-- **Strictly decreasing heights below an internal vertex**: the vertex is strictly higher than
the tops of its two subtrees, and both subtrees have strictly decreasing heights.

Source: derived here. -/
theorem descending_node (h : ℝ) (l r : MergeTree) :
    (node h l r).Descending ↔ l.top < h ∧ r.top < h ∧ l.Descending ∧ r.Descending := by
  rw [Descending]

/-- **Generic merge trees, unfolded**: strictly decreasing heights, pairwise distinct.

Source: derived here. -/
theorem isGeneric_iff (T : MergeTree) : T.IsGeneric ↔ T.Descending ∧ T.heights.Nodup := by
  unfold IsGeneric; rfl

/-- **The barcode of a leaf** of height $h$ is $(h, \emptyset)$.

Source: derived here. -/
theorem elderBars_leaf (h : ℝ) : (leaf h).elderBars = (h, 0) := by
  unfold elderBars; rfl

/-- **The barcode of a tree with an internal top vertex** of height $h$ whose subtrees give
$(b, M)$ and $(b', M')$ is $(\min(b, b'), M + M' + \{(\max(b, b'), h)\})$.

Source: derived here. -/
theorem elderBars_node (h : ℝ) (l r : MergeTree) :
    (node h l r).elderBars = (min l.elderBars.1 r.elderBars.1,
      l.elderBars.2 + r.elderBars.2 + {(max l.elderBars.1 r.elderBars.1, h)}) := by
  rw [elderBars]

/-- **Realizing a strict barcode, unfolded**: the tree is generic, its oldest branch is born at
$b_0$ and its finite bars are those of the barcode.

Source: derived here. -/
theorem realizes_iff (T : MergeTree) (B : StrictBarcode n) :
    T.Realizes B ↔ T.IsGeneric ∧ T.elderBars.1 = B.birth 0 ∧ T.elderBars.2 = B.finiteBars := by
  unfold Realizes; rfl

-- Unfold `MergeTree.numLeaves`, `MergeTree.mapHeights` and `MergeTree.CombinatoriallyEquivalent`.
theorem numLeaves_leaf (h : ℝ) : (leaf h).numLeaves = 1 := by
  unfold numLeaves; rfl

theorem numLeaves_node (h : ℝ) (l r : MergeTree) :
    (node h l r).numLeaves = l.numLeaves + r.numLeaves := by
  rw [numLeaves]

theorem mapHeights_leaf (f g : ℝ → ℝ) (h : ℝ) : (leaf h).mapHeights f g = leaf (f h) := by
  unfold mapHeights; rfl

theorem mapHeights_node (f g : ℝ → ℝ) (h : ℝ) (l r : MergeTree) :
    (node h l r).mapHeights f g = node (g h) (l.mapHeights f g) (r.mapHeights f g) := by
  rw [mapHeights]

theorem combinatoriallyEquivalent_iff (T T' : MergeTree) :
    T.CombinatoriallyEquivalent T' ↔
      ∃ f g : ℝ → ℝ, StrictMono f ∧ StrictMono g ∧ Iso (T.mapHeights f g) T' := by
  unfold CombinatoriallyEquivalent; rfl

end MergeTree

/-- **Tree realization number of a strict barcode.** $R(B)$ is the number of isomorphism classes
of generic merge trees whose barcode by the elder rule is the strict barcode $B$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Section 2.3, p. 13, and Proposition 2.20, p. 15) (not read; unverified)][curry2021trees2]. -/
noncomputable def treeRealizationNumber (B : StrictBarcode n) : ℕ :=
  Set.ncard {c : Quot MergeTree.Iso | ∃ T, Quot.mk _ T = c ∧ T.Realizes B}

/-- **The tree realization number, unfolded**: the number of classes, under isomorphism, of merge
trees realizing the strict barcode.

Source: derived here. -/
theorem treeRealizationNumber_def (B : StrictBarcode n) :
    treeRealizationNumber B =
      Set.ncard {c : Quot MergeTree.Iso | ∃ T, Quot.mk _ T = c ∧ T.Realizes B} := by
  unfold treeRealizationNumber; rfl

end Domains.Biology.Phylogenetics.BarcodeRealization
