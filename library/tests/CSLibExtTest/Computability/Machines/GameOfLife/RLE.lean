/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import CSLibExt.Computability.Machines.GameOfLife.RLE
#print axioms Cslib.Computability.GameOfLife.RLE.sample_iff
#print axioms Cslib.Computability.GameOfLife.RLE.state_bounds
#print axioms Cslib.Computability.GameOfLife.RLE.mem_state_iff
namespace Cslib.Computability.GameOfLife.RLE

/-- Kernel regression: a vertical blinker and malformed bodies are distinguished. -/
theorem blinker_checked :
    (decodeBody 3 3 "bo$bo$bo!").map (fun runs =>
      [sample runs ![1, 0], sample runs ![1, 1], sample runs ![1, 2],
       sample runs ![0, 1], sample runs ![2, 1]]) = some [true, true, true, false, false] ∧
    decodeBody 3 3 "0o!" = none ∧
    decodeBody 3 3 "4o!" = none ∧
    decodeBody 3 3 "bo$bo$bo" = none ∧
    decodeBody 3 3 "o!o" = none := by
  decide

end Cslib.Computability.GameOfLife.RLE

#print axioms Cslib.Computability.GameOfLife.RLE.blinker_checked
