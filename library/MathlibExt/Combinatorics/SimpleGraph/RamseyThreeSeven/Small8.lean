/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Coverage
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Catalogues

/-!
Checked extension tables for cores on 8 vertices.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset

/-- Extensions from representative 1 on 4 vertices to 8 vertices. -/
@[expose] public def table8_4_0 : Table #[8, 4, 2, 1] 3 3 2 7 c8 where
  entries := [⟨[10, 5, 3], 1, #[5, 7, 0, 1, 2, 6, 4, 3]⟩,
   ⟨[12, 5, 3], 1, #[5, 0, 7, 1, 6, 2, 4, 3]⟩,
   ⟨[12, 10, 3], 1, #[0, 5, 1, 7, 6, 2, 4, 3]⟩,
   ⟨[12, 10, 5], 1, #[0, 1, 5, 7, 6, 4, 2, 3]⟩]
  valid := by decide +kernel

/-- Extensions from representative 2 on 4 vertices to 8 vertices. -/
@[expose] public def table8_4_1 : Table #[10, 5, 2, 1] 3 3 2 6 c8 where
  entries := [⟨[12, 10, 5], 2, #[0, 7, 1, 5, 6, 2, 4, 3]⟩]
  valid := by decide +kernel

/-- Extensions from representative 3 on 4 vertices to 8 vertices. -/
@[expose] public def table8_4_2 : Table #[12, 12, 3, 3] 3 3 2 5 c8 where
  entries := []
  valid := by decide +kernel

/-- Extensions from representative 1 on 5 vertices to 8 vertices. -/
@[expose] public def table8_5_0 : Table #[24, 20, 10, 5, 3] 3 2 1 5 c8 where
  entries := [⟨[24, 1], 0, #[4, 1, 2, 5, 6, 3, 7, 0]⟩,
   ⟨[20, 2], 0, #[0, 5, 4, 3, 7, 2, 6, 1]⟩,
   ⟨[16, 3], 0, #[4, 7, 0, 3, 5, 6, 2, 1]⟩,
   ⟨[20, 3], 1, #[6, 2, 7, 0, 3, 5, 4, 1]⟩,
   ⟨[24, 3], 1, #[2, 6, 0, 7, 3, 5, 4, 1]⟩,
   ⟨[10, 4], 0, #[0, 4, 5, 7, 3, 2, 6, 1]⟩,
   ⟨[8, 5], 0, #[4, 0, 7, 5, 3, 6, 2, 1]⟩,
   ⟨[10, 5], 1, #[6, 7, 2, 3, 0, 5, 4, 1]⟩,
   ⟨[24, 5], 1, #[2, 0, 6, 3, 7, 5, 4, 1]⟩,
   ⟨[20, 10], 1, #[0, 2, 3, 6, 7, 5, 4, 1]⟩]
  valid := by decide +kernel

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
