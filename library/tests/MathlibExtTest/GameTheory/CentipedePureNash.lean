/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CentipedePureNash

namespace MathlibExtTest.GameTheory.CentipedePureNash

open MathlibExt.GameTheory MathlibExt.GameTheory.Centipede
  MathlibExt.GameTheory.CentipedePureNash

-- Taking at every node is a Nash equilibrium.
example : (waitThenTake 4 96 4 false 0).IsNash := (isNash_iff _).mpr ⟨rfl, rfl⟩

-- Passing first is never Nash, whatever happens later.
example : ¬ (waitThenTake 4 96 4 false 1).IsNash := fun h ↦
  absurd ((isNash_iff _).mp h).1 (by decide)

-- Both first opportunities are takes; every later node passes. This is still Nash: Nash does not
-- imply sequential optimality, and the other 94 decisions are unrestricted.
example : (PerfectInfoGame.Profile.node false _ 0 fun k ↦ match k with
    | 0 => .leaf _
    | 1 => PerfectInfoGame.Profile.node true _ 0 fun k ↦ match k with
      | 0 => .leaf _
      | 1 => waitThenTake 4 94 6 false 94 : (game 4 96 4 false).Profile).IsNash :=
  (isNash_iff _).mpr ⟨rfl, rfl⟩

end MathlibExtTest.GameTheory.CentipedePureNash
