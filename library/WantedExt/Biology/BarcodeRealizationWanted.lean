/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BarcodeRealization
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Setoid.Basic

/-!
# The tree realization number of a barcode: the counting formulas

For a strict barcode with pairwise distinct endpoints, the number of isomorphism classes of generic
merge trees whose barcode by the elder rule is the barcode is the product of the indices of its
finite bars, and the product of the left inversion counts of its permutation type. The two
products agree
(`Domains.Biology.Phylogenetics.BarcodeRealization.StrictBarcode.prod_index_eq_leftInversionProd`).

For combinatorial equivalence of merge trees
(`Domains.Biology.Phylogenetics.BarcodeRealization.MergeTree.CombinatoriallyEquivalent`), the
number of classes of generic merge trees whose barcode has a given permutation type is the product
of its left inversion counts, and the classes of generic merge trees with $n + 1$ leaves are in
bijection with the maximal chains of the lattice of partitions of an $(n + 1)$-element set.
-/

public section

namespace Domains.Biology.Phylogenetics.BarcodeRealization

open MetaMathlibExt.LeftInversionVector

/-- **Index formula for the tree realization number.** For a strict barcode $B$ with finite bars
$I_1, \dots, I_n$, none of whose deaths equals a birth, so that its endpoints are pairwise
distinct, the number of isomorphism classes of generic merge trees whose barcode by the elder rule
is $B$ is $R(B) = \prod_{j=1}^n \mu(I_j)$, where the index $\mu(I_j)$ is the number of other bars
of $B$, the infinite bar included, that contain $I_j$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Proposition 2.20, p. 15) (not read; unverified)][curry2021trees2], stated there for every strict
barcode (Definition 2.18, p. 13) (not read; unverified); the condition that no death equals a birth
gives the pairwise distinct endpoints of the strict barcodes of the ATLAS roadmap page
*Tree realization number of a barcode*. -/
theorem_wanted StrictBarcode.treeRealizationNumber_eq_prod_index {n : ℕ} (B : StrictBarcode n)
    (hB : ∀ i j, B.death i ≠ B.birth j) :
    treeRealizationNumber B = ∏ j, B.index j

/-- **The tree realization number is a product of left inversion counts.** For a strict barcode $B$
with $n$ finite bars, none of whose deaths equals a birth, so that its endpoints are pairwise
distinct, the number of isomorphism classes of generic merge trees whose barcode by the elder rule
is $B$ is $R(B) = \prod_{i=1}^n l_i(\sigma(B))$, where $\sigma(B)$ is the permutation type of $B$
and $l_i$ are its left inversion counts; in particular $R(B)$ depends only on $\sigma(B)$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Lemma 3.4, p. 20) (not read; unverified)][curry2021trees2], stated there for every strict barcode
(Definition 2.18, p. 13) (not read; unverified); the condition that no death equals a birth gives
the pairwise distinct endpoints of the strict barcodes of the ATLAS roadmap page
*Tree realization number of a barcode*. -/
theorem_wanted StrictBarcode.treeRealizationNumber_eq_leftInversionProd {n : ℕ}
    (B : StrictBarcode n) (hB : ∀ i j, B.death i ≠ B.birth j) :
    treeRealizationNumber B = leftInversionProd B.permType

/-- **Counting combinatorial classes of merge trees by permutation type.** For a permutation
$\sigma$ of $n$ letters, the number of combinatorial equivalence classes of generic merge trees
whose barcode by the elder rule is a strict barcode of permutation type $\sigma$ is
$R(\sigma) = \prod_{i=1}^n l_i(\sigma)$, the product of the left inversion counts of $\sigma$.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Lemma 3.17, p. 26, and the remark after Lemma 3.4, p. 20)
(not read; unverified)][curry2021trees2]; the ATLAS roadmap page *Tree realization number of a
barcode* (item 2). -/
theorem_wanted ncard_combinatorialClasses_eq_leftInversionProd {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.ncard {c : Quot MergeTree.CombinatoriallyEquivalent |
      ∃ (T : MergeTree) (B : StrictBarcode n), Quot.mk _ T = c ∧ B.permType = σ ∧ T.Realizes B} =
      leftInversionProd σ

/-- **Combinatorial classes of merge trees and maximal chains of partitions.** For every natural
number $n$, the combinatorial equivalence classes of generic merge trees with $n + 1$ leaves are in
bijection with the maximal chains of the lattice of partitions of a set of $n + 1$ elements,
ordered by refinement.

Source: [J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari and B. Mallery, *From trees to barcodes
and back again II: Combinatorial and probabilistic aspects of a topological inverse problem*
(Definition 3.18, p. 26, and Theorem 3.19, p. 27) (not read; unverified)][curry2021trees2]; the
ATLAS roadmap page *Tree realization number of a barcode* (item 3). -/
theorem_wanted nonempty_combinatorialClasses_equiv_maxChains (n : ℕ) :
    Nonempty ({c : Quot MergeTree.CombinatoriallyEquivalent //
        ∃ T : MergeTree, Quot.mk _ T = c ∧ T.IsGeneric ∧ T.numLeaves = n + 1} ≃
      {s : Set (Setoid (Fin (n + 1))) // IsMaxChain (· ≤ ·) s})

end Domains.Biology.Phylogenetics.BarcodeRealization
