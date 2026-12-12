/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Assembly.TwoFactorShortestSuperstring
public meta import CSLibExt.Bioinformatics.Assembly.TwoFactorShortestSuperstring

open FactorJoin Cslib.Bioinformatics.Assembly
#guard StringOverlap.merge [1,2,1] [1,2] == [1,2,1,2]
#guard StringOverlap.merge [1,2] [2,1] == [1,2,1]
#guard StringOverlap.merge [2,1] [1,2] == [2,1,2]
#guard StringOverlap.merge ([] : List Nat) [1] == [1]
example : (∀ z,([1,2] : List Nat) <:+: z ∧ [2,1] <:+: z → 3≤z.length) := by
  have h := (shortest [1,2] [2,1]).2 [1,2,1]
  exact (h.2 (by decide +revert)).2
