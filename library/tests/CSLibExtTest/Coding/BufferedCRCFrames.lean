/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.BufferedCRCFrames

open CSLibExt.Coding.FixedLengthCRCFramesWanted CSLibExt.Coding.FixedLengthCRCFrames

-- A leading zero is part of the returned list, not padding removed by polynomial evaluation.
example : (parser 2 3 3).runFrom .idle (encodeFrame 2 3 [false, true, false]) =
    (.idle, [.accept [false, true, false]]) := by rfl

-- The empty payload still requires a complete two-bit check field.
example : (parser 2 0 3).runFrom .idle (encodeFrame 2 3 []) = (.idle, [.accept []]) := by rfl
