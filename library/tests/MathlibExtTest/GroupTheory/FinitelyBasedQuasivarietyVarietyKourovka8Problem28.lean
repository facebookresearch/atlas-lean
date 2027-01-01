/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28

open MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28Wanted
open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

example : ¬ finitelyBasedQuasivarietyGeneratesFinitelyBased :=
  finitelyBasedQuasivarietyGeneratesFinitelyBased_refuted

example : ∃ Q : Set QuasiIdentity, Q.Finite ∧
    ∀ S : Finset (FreeGroup ℕ), ¬ ∀ (G : Type) [Group G],
      SatisfiesLaws (generatedLaws Q) G ↔ SatisfiesLaws (S : Set (FreeGroup ℕ)) G := by
  by_contra! h
  apply finitelyBasedQuasivarietyGeneratesFinitelyBased_refuted
  intro Q hQ
  exact h Q hQ
