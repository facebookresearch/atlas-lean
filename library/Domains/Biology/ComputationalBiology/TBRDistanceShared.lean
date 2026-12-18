/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs

/-!
# The tree bisection and reconnection distance

One tree bisection and reconnection step (`IsTBRStep`), reachability in `k` steps (`TBRReachIn`) and
the TBR distance `tbrDist` between unrooted binary phylogenetic trees, with restrictions compared
through displayed quartets (`RestrictionsAgree`). They were moved unchanged out of
`WantedExt/Biology/ComputationalBiology/TBRAgreementForestWanted.lean`, so that proved libraries can
use them.

Sources: B. L. Allen and M. Steel, "Subtree transfer operations and their induced metrics on
evolutionary trees", Annals of Combinatorics 5 (2001) 1–15, doi:10.1007/s00026-001-8006-8,
Definitions 1.1, 2.3, 2.6, 2.12 and Theorem 2.13; C. Semple and M. Steel, *Phylogenetics*,
Oxford University Press, 2003, Corollary 6.3.8; M. Bordewich and C. Semple, "On the
computational complexity of the rooted subtree prune and regraft distance", Annals of
Combinatorics 8 (2005) 409–423, doi:10.1007/s00026-004-0229-z.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The restrictions `T|L` and `T'|L` agree: `T` and `T'` display the same quartets on any four
distinct taxa of `L`. -/
def RestrictionsAgree (T T' : UnrootedBinaryTree X) (L : Finset X) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, [a, b, c, d].Nodup →
    (DisplaysQuartet T a b c d ↔ DisplaysQuartet T' a b c d)

/-- `T'` is obtained from `T` by one **tree bisection and reconnection**: some set of taxa `A`
is a side of an edge of both trees, and the restrictions of `T` and `T'` to `A` and to its
complement agree. -/
def IsTBRStep (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ A : Finset X, A ∈ edgeSplits T ∧ A ∈ edgeSplits T' ∧ RestrictionsAgree T T' A ∧
    RestrictionsAgree T T' Aᶜ

/-- `T` is transformed into a tree isomorphic to `T'` by `k` TBR operations. -/
def TBRReachIn (k : ℕ) (T T' : UnrootedBinaryTree X) : Prop :=
  ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧ (f (Fin.last k)).Iso T' ∧
    ∀ i : Fin k, IsTBRStep (f i.castSucc) (f i.succ)

/-- The **TBR distance** `d_TBR(T, T')`: the least number of TBR operations transforming `T`
into `T'`. -/
noncomputable def tbrDist (T T' : UnrootedBinaryTree X) : ℕ :=
  sInf {k | TBRReachIn k T T'}

end WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
