/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TBRNeighbourhood
public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Dist

/-!
# Size of the TBR neighbourhood of an unrooted binary tree

The taxa are numbered by `Fin n`. We compare trees up to label-preserving isomorphism.
-/

public section

namespace Biology.Phylogenetics.TBR

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

/-- For every unrooted binary phylogenetic tree `T` on `n ≥ 4` leaves, count only
moves changing the topology. An operation specifies the cut edge and the output tree;
a neighbour records just the output. Trees with the same labelled topology count once.

* Two different TBR operations with isomorphic outputs must both be nearest-neighbour
  interchanges across an internal edge, each moving the branch at its own cut.
* There are `4(n − 2)(n − 3)` SPR operations and `2(n − 3)(2n − 7)` SPR neighbours.
  SPR keeps the old attachment point on one side of the cut.
* Write Γ for the sum of `|A| |B|` over splits `A | B` with both sides of size at
  least two, counted once using any reference leaf. There are `4Γ − 4(n − 2)(n − 3)`
  TBR operations and `4Γ − (4n − 2)(n − 3)` TBR neighbours. On four leaves Γ is four
  and there are two TBR neighbours.
* Among trees on the same leaves the maximum TBR neighbourhood size occurs precisely
  on caterpillars (all vertices on or adjacent to a single path). Its value is
  `(2n³ − 12n² + 16n + 6)/3`. The minimizers are exactly the unrooted complete trees
  (join two smallest branches repeatedly until three remain). Their neighbourhood
  sizes differ from `4n²⌊log₂ n⌋` by at most `C n²` for all sufficiently large `n`,
  with a single constant `C` independent of the tree.

Source: ATLAS, *Size of the TBR neighbourhood of an unrooted binary tree*, items 1–4;
[P. J. Humphries and T. Wu, *On the neighbourhoods of trees*, arXiv (2012)
(Lemma 3.1, Theorem 3.3, Corollary 3.4 after Allen and Steel, Theorems 3.5 and 3.6,
Corollary 4.2, Theorem 4.5 and Corollary 4.8)][humphries2012neighbourhoods]
(not read; unverified). Published edition: [P. J. Humphries and T. Wu, *On the
neighbourhoods of trees*, IEEE/ACM TCBB 10(3) (2013), 721–728][humphries2013neighbourhoods]
(not read; unverified). Numbering refers to the arXiv edition. -/
public theorem_wanted tbr_neighbourhood_size :
    (∀ n : ℕ, 4 ≤ n → ∀ T : UnrootedBinaryTree (Fin n),
      (∀ U V A B, IsTBRAt T U A → IsTBRAt T V B → s(A, Aᶜ) ≠ s(B, Bᶜ) → U.Iso V →
        IsNNIAt T U A ∧ IsNNIAt T V B) ∧
      Nat.card (operations (IsSPRAt T)) = 4 * (n - 2) * (n - 3) ∧
      Nat.card (neighbourhood (IsSPRAt T)) = 2 * (n - 3) * (2 * n - 7) ∧
      (∀ a : Fin n,
        Nat.card (operations (IsTBRAt T)) + 4 * (n - 2) * (n - 3) = 4 * splitProductSum T a ∧
        Nat.card (neighbourhood (IsTBRAt T)) + (4 * n - 2) * (n - 3) = 4 * splitProductSum T a ∧
        (n = 4 → splitProductSum T a = 4 ∧ Nat.card (neighbourhood (IsTBRAt T)) = 2)) ∧
      ((∀ U : UnrootedBinaryTree (Fin n),
        Nat.card (neighbourhood (IsTBRAt U)) ≤ Nat.card (neighbourhood (IsTBRAt T))) ↔
        IsCaterpillarForest T.G) ∧
      (IsCaterpillarForest T.G → 3 * Nat.card (neighbourhood (IsTBRAt T)) + 12 * n ^ 2 =
        2 * n ^ 3 + 16 * n + 6) ∧
      ((∀ U : UnrootedBinaryTree (Fin n),
        Nat.card (neighbourhood (IsTBRAt T)) ≤ Nat.card (neighbourhood (IsTBRAt U))) ↔
        IsComplete T)) ∧
    ∃ C N : ℕ, ∀ n : ℕ, 4 ≤ n → N ≤ n → ∀ T : UnrootedBinaryTree (Fin n), IsComplete T →
      Nat.dist (Nat.card (neighbourhood (IsTBRAt T))) (4 * n ^ 2 * Nat.log 2 n) ≤ C * n ^ 2

end Biology.Phylogenetics.TBR
