/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Formula

/-!
# Variable order and layout size

Repeated labels and a sparse label set require only two columns.
The row starts at the next position.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : Translate.names [[(99, true), (2, true), (99, true)]] = [99, 2] := by decide

example : Packed (Translate.columns [99, 2])
    (Translate.rows 2 [[(99, true), (2, true), (99, true)]]) 264 :=
  Translate.packed _ _
