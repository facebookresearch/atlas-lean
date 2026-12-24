/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ColumnProduct
meta import CSLibExt.Complexity.ColumnProduct

/-! # Product bits, carries beyond a word boundary, and zero padding -/

open Cslib.Complexity.ColumnProduct

#guard boundedCheck [] [true,true] [false,false]
#guard !(boundedCheck [] [true] [true])
#guard boundedCheck [true,true,true] [true,true,true] [true,false,false,false,true,true]
#guard !(boundedCheck [true,true,true] [true,true,true] [true,false,false,false,true])
#guard boundedCheck [true,true,false] [false,true] [false,true,true,false,false]
#guard !(boundedCheck [true,true,false] [false,true] [false,true,true,false,true])
