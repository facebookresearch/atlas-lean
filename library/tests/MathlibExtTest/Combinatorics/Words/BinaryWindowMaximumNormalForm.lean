/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryWindowMaximumNormalForm
public meta import MathlibExt.Combinatorics.Words.BinaryWindowMaximumNormalForm

open WindowPeak
#guard peak 4 (fun i => decide (i=1 ∨ i=2)) 2 == 2
