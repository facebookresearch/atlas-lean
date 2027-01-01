/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.RankUnbounded

open MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared

example : ∃ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G ∧
    MaximalFullPrimeSupersoluble G ∧ ∃ A B : Subgroup G, IsChiefFactor A B ∧
      ∃ p k : ℕ, p.Prime ∧ B.relIndex A = p ^ k ∧ 2 ≤ k :=
  rankUnbounded_holds 1
