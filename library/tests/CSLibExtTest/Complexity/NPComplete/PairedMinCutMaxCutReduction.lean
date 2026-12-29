/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PairedMinCutMaxCutReduction

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)
open CSLibExt.Complexity.NPComplete.PairedMinCut

example : pairedMinCutDec (maxCutToPairedMinCut (bitEncode ((2, [(0, 1)], 1) : MaxCutInstance))) =
    true := by decide

example : pairedMinCutDec (maxCutToPairedMinCut (bitEncode ((2, [(0, 1)], 2) : MaxCutInstance))) =
    false := by decide

example : pairedMinCutDec (maxCutToPairedMinCut (bitEncode ((2, [(0, 0)], 0) : MaxCutInstance))) =
    false := by decide

example : pairedMinCutDec (maxCutToPairedMinCut [true]) = false := by decide
