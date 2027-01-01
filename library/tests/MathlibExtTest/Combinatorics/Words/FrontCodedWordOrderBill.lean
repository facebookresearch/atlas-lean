/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FrontCodedWordOrderBill
public meta import MathlibExt.Combinatorics.Words.FrontCodedWordOrderBill

open FrontBill
#guard (Finset.Icc 1 [1,1,2].length).image (fun i => [1,1,2].take i) ==
  { [1],[1,1],[1,1,2] }
