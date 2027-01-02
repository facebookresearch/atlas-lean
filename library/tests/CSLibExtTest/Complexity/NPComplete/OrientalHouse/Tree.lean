/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Tree

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Core

example : (sewing 6 true).seams.Forest := core_forest (by decide) (by decide) true

-- The second seed block returns to the first instead of using a second
-- bond to the trunk, which would form a square cycle.
example : Parent 1 false (-6, -21) (-6, -20) := Parent.spur 0 _ ⟨rfl, .inr (.inl rfl)⟩
