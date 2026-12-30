/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TBRAgreementForest

/-! # Tests for TBR distance and agreement forests -/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] (T U : UnrootedBinaryTree X)

-- The separating edge may move when passing to a different representative on the union.
example (A B : Finset X) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : RestrictionsAgree T U (A ∪ B)) (hd : Disjoint (spanVerts T A) (spanVerts T B)) :
    ∃ S ∈ edgeSplits U, A ⊆ S ∧ B ⊆ Sᶜ :=
  (disjoint_spanVerts_iff_exists_split ha hb).mp
    (transfer_disjoint h Finset.subset_union_left Finset.subset_union_right hd)

-- In particular the zero case allows different representatives of the same tree.
example : tbrDist T U = 0 ↔ T.Iso U := by
  rw [tbrDist_eq_mafNumber]
  exact (mafNumber_isMetric T U T).1

-- The infimum is attained, even without a reachability hypothesis.
example : TBRReachIn (tbrDist T U) T U := by
  obtain ⟨P, hp, he⟩ := optimal T U
  rw [tbrDist_eq_mafNumber]
  exact tbrReachIn_of_agreementForest hp he

-- A forest need not be optimal to give an upper bound.
example (P : Finpartition (Finset.univ : Finset X)) (h : IsAgreementForest T U P)
    (he : P.parts.card = 2) : tbrDist T U ≤ 1 :=
  Nat.sInf_le (tbrReachIn_of_agreementForest h he)

example (h : TBRReachIn 1 T U) (hne : ¬ T.Iso U) : tbrDist T U = 1 := by
  rw [tbrDist_eq_mafNumber]
  have hpos := mt (mafNumber_isMetric T U T).1.mp hne
  have hle := mafNumber_le_of_tbrReachIn h
  omega
