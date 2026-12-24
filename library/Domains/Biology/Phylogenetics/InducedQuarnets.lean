/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.QuarnetBlobTrees

/-! # Inducing triangle-free quarnets in branch coordinates

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d
and “Squirrel: Main Algorithm.”
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuarnetPuzzling

/-- A four-set is resolved by a blobtree split if two selected labels are on each side.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d and Step A3. -/
def BlobTree.Displays {n : ℕ} (T : BlobTree n) (L : FourSet (Taxon n))
    (ρ : Finset (Finset (Taxon n))) : Prop :=
  ∃ A ∈ T.splits, TwoTwo A L.val ∧ ρ = restrictedSides A L.val

/-- Read a chosen label from each occupied branch of a cycle, in order. When
there is at most one chosen label per branch, the minimum just selects that label.

Derived here to express pruning and suppressing empty nonreticulate vertices.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d. -/
def occupiedOrder {n : ℕ} (L : FourSet (Taxon n)) (order : List (Finset (Taxon n))) :
    List (Taxon n) :=
  order.filterMap fun B => if h : (L.val ∩ B).Nonempty then some ((L.val ∩ B).min' h) else none

/-- At an unresolved four-leaf star of the blobtree, select one leaf per occupied
branch. If the reticulation branch is occupied, the result remains a four-cycle.
If it is empty, deleting the reticulation breaks the cycle into a path; the first
and last two leaves in path order give the quartet split.

Derived here from the source's five restriction operations, conditional on the
four-set meeting four distinct branches of this expanded vertex.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d
and the definition of restriction after Eq. (3). -/
def Decoration.InducesAtStar {n : ℕ} (D : Decoration n) (P : Finset (Finset (Taxon n)))
    (L : FourSet (Taxon n)) (q : Shape (Taxon n)) : Prop :=
  (∀ B ∈ P, (L.val ∩ B).card ≤ 1) ∧
    ∃ tail : List (Finset (Taxon n)),
      let order := D.below :: tail
      order.Nodup ∧ order.toFinset = P ∧ cyclicPairs order = D.pairs ∧
      let occ := occupiedOrder L order
      occ.Nodup ∧ occ.toFinset = L.val ∧
      ((∃ r ∈ L.val ∩ D.below, q = .cycle (cyclicPairs occ) r) ∨
        (Disjoint L.val D.below ∧ ∃ a b c d, occ = [a, b, c, d] ∧ q = .quartet {{a, b}, {c, d}}))

/-- The tf-quarnet induced by a network on four selected leaves, in its split/branch
representation. A resolving split gives a quartet. Otherwise the four branches at
the unique unresolved blobtree vertex are handled by the decorated-cycle restriction.

Derived here: the split case also covers branches sharing an attachment through a
triangle suppressed by the tf-quarnet restriction.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Fig. 9d,
and the restriction definition following Eq. (3). -/
def Network.Induces {n : ℕ} (N : Network n) (L : FourSet (Taxon n)) (q : Shape (Taxon n)) : Prop :=
  (∃ ρ, N.tree.Displays L ρ ∧ q = .quartet ρ) ∨
    ((∀ ρ, ¬ N.tree.Displays L ρ) ∧
      ∃ C D, N.decoration C = some D ∧ D.InducesAtStar (blocksAt N.tree C) L q)

/-- The given dense input is exactly the tf-quarnet profile of this network.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Theorem 1. -/
def Network.HasProfile {n : ℕ} (N : Network n) (Q : DenseInput (Taxon n)) : Prop :=
  ∀ L, N.Induces L (Q.shape L)

end Domains.Biology.Phylogenetics.QuarnetPuzzling
