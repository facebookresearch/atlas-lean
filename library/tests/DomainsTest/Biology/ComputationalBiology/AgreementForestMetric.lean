/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.AgreementForestMetric

/-! # Tests for the agreement forest metric -/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] (T U W : UnrootedBinaryTree X)

example : mafNumber T T = 0 :=
  (mafNumber_isMetric T T T).1.mpr ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

example (h : ¬T.Iso U) : 0 < mafNumber T U :=
  Nat.pos_of_ne_zero (mt (mafNumber_isMetric T U T).1.mp h)

-- Changing the representative of the first isomorphism class preserves the distance.
example (h : T.Iso U) : mafNumber T W = mafNumber U W := by
  obtain ⟨hz, hs, ht⟩ := mafNumber_isMetric T U W
  have ht' := (mafNumber_isMetric U T W).2.2
  have := hz.mpr h
  omega

example : mafNumber T W - mafNumber U W ≤ mafNumber U T := by
  obtain ⟨_, hs, ht⟩ := mafNumber_isMetric T U W
  omega
