/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Labels

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : (weights 0 6 100 [0, 2, 3]).length = 11 := length_weights _ _ _ _

example : Valid (weights 0 6 100 [0, 2, 3]) (bits 0 6 [0, 2, 3]) :=
  valid_bits _ _ _ _
