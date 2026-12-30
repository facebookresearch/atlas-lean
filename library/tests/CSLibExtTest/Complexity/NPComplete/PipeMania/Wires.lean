/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PipeMania.Wires

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch

/-- A singleton occurrence returns to its own port, while shared labels may change slot. -/
example : wiring [[3, 2, 0], [1, 3, 2]] =
    [((0, 0), (1, 0)), ((0, 1), (1, 2)), ((0, 2), (1, 3)), ((0, 3), (0, 3)),
     ((1, 0), (0, 0)), ((1, 1), (1, 1)), ((1, 2), (0, 1)), ((1, 3), (0, 2))] := by
  decide

/-- The polynomial-time wiring map uses just the explicit rows, not the size of the universe. -/
example : Cslib.Complexity.PolynomialEncoding.PolyRaw wiring := polyRaw_wiring

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch
