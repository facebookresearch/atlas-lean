/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Intel8086.Binary

namespace CslibTest.Machines.Intel8086.BinaryTests

open Cslib.Machines.Intel8086

-- Check the segment operand as well as the jump's offset operand.
example : (Binary.bytes.drop Binary.startOffset).take 5 = [0xea, 0x37, 0, 0xc0, 0x07] := by decide
-- Check a second near CALL: the main loop calls Read using its relative operand.
example : (Binary.bytes.drop (Binary.mainOffset + 7)).take 3 = [0xe8, 0x69, 0] ∧
    Binary.mainOffset + 10 + 0x69 = Binary.readOffset := by decide
-- Check the next near CALL, which reaches Eval after the reader returns.
example : (Binary.bytes.drop (Binary.mainOffset + 10)).take 3 = [0xe8, 0x49, 1] ∧
    Binary.mainOffset + 13 + 0x149 = Binary.evalOffset := by decide

end CslibTest.Machines.Intel8086.BinaryTests
