/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Palette

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- No selector is needed to start with all test contacts fresh. -/
example (B : List PlacedCell) (h : Plays [] start B) : Fresh B 0 :=
  (prior_blocks (n := 0) (by simpa using h)).fresh
