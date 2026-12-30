/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Recover

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- The stage-zero wire color of port zero lies outside the protected interval `Hub i`. -/
example (i : ℕ) : ¬Hub i (wire i 0 0) := (wire_zone (by decide) (by decide)).2

/-- The last terminal still belongs to this selector, not the next. -/
example (i : ℕ) : Zone i (wire i 2 401) := (wire_zone (by decide) (by decide)).1
