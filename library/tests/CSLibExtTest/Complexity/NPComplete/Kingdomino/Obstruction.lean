/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Obstruction

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- In a selector skeleton, the top sites of ports 0 and 2 are distinct. -/
example {B : List PlacedCell} {i : ℕ} (s : Skeleton B i) : s.top 0 ≠ s.top 2 :=
  s.inj.ne (by decide)

/-- The coordinate box of a selector skeleton’s covering set has at most 400 sites. -/
example {B : List PlacedCell} {i : ℕ} (s : Skeleton B i) : (Selector.box s.sites).card ≤ 400 :=
  Selector.box_card s.bound
