/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SchreierTransversal
public import MathlibExt.RepresentationTheory.InducedCharacterCoinduced
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Data.Set.Card

@[expose] public section

set_option autoImplicit false

namespace Subgroup.RightTransversal

/-- **Counting the generator positions outside the coset tree.** If `s : Fin m → G`
generates `G` and `H` has finite index `n`, there are representatives rooted at the identity
coset and a discovery tree with one defining transition into each nonroot right coset.
A natural-valued depth increases along tree transitions, so these transitions form a rooted
tree reaching every coset. The chosen representatives have identity Schreier factors on the
tree transitions. Of the `n * m` coset–generator positions, the tree uses `n - 1`, leaving
exactly `n * m - (n - 1)` positions. Repeated entries of `s` retain their distinct indices;
only the tree positions are discarded, even if other positions also have identity factors.

Source: A. Hulpke, *Notes on Computational Group Theory*, Spring 2010, §I.4, Note I.19,
p. 10, and §III.8, the paragraph before Theorem III.30, p. 82:
https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf. -/
public theorem_wanted exists_cosetDiscoveryTree_ncard
    (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    (m n : ℕ) (s : Fin m → G)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (hindex : H.index = n) :
    let Q := Representation.InducedCharacter.RightCosets H
    let root : Q := Quotient.mk'' (1 : G)
    let next : Q × Fin m → Q := fun p ↦
      Representation.InducedCharacter.cosetMul p.1 (s p.2)
    ∃ (T : H.RightTransversal) (tree : Set (Q × Fin m)) (depth : Q → ℕ),
      let rep : Q ≃ (T : Set G) := T.2.rightQuotientEquiv
      (rep root : G) = 1 ∧
      Set.BijOn next tree {q | q ≠ root} ∧
      depth root = 0 ∧
      (∀ p ∈ tree, depth p.1 < depth (next p)) ∧
      (∀ p : Q × Fin m, rep (next p) = T.schreierRep (rep p.1) (s p.2)) ∧
      (∀ p ∈ tree, T.schreierFactor (rep p.1) (s p.2) = 1) ∧
      Nat.card (Q × Fin m) = n * m ∧
      tree.ncard = n - 1 ∧
      (Set.univ \ tree).ncard = n * m - (n - 1)

end Subgroup.RightTransversal
