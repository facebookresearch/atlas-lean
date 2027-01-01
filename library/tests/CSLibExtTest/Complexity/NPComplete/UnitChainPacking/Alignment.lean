/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Alignment

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : (∑ k ∈ Finset.range 4, if 3 + k < 5 then 1 else 0) = 2 :=
  prefix_count 4 3 5

example : (∑ k ∈ Finset.range 4, if 3 + k < 2 then 1 else 0) = 0 :=
  prefix_count 4 3 2
