/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.PortTags

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse PortTags

-- The right sector of a unary gate does not reach the other side.
example (i : Idx .north) : gateNext .north (i, 4) = (i, 3) := by revert i; decide
