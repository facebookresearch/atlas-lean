/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.ToTM2

/-!
# Tests for the simulation of multi-tape machines by stack machines

These examples check the extended input tape and the pure effects of one step on the stacks.
-/

namespace Cslib.Turing.MultiTapeTM.ToTM2.Tests

-- The extended input tape: a blank, the input bits, and the end marker.
example : inExt [true, false] = [some none, some (some true), some (some false), none] := rfl

-- Moving the input head right passes over an input bit but stops at the end marker.
example : inOp .pos [] [some (some true), none] = ([some (some true)], [none]) := rfl

example : inOp .pos [some none] [none] = ([some none], [none]) := rfl

-- Moving the input head left at the left end leaves the stacks unchanged.
example : inOp .neg [] [none] = ([], [none]) := rfl

-- Writing a bit on an empty work tape and moving right leaves the bit behind the head.
example : tapeOp (some (some true)) .pos [] [] = ([some true], []) := rfl

-- Moving left at the left end of a work tape reads a blank.
example : mvOp .neg [] [] = ([], [none]) := rfl

-- Output bits are pushed on the reversed output stack.
example : outOp (some true) [false] = [true, false] := rfl

example : outOp none [false] = [false] := rfl

end Cslib.Turing.MultiTapeTM.ToTM2.Tests
