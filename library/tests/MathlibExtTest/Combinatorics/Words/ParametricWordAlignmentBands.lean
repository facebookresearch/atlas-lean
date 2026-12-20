/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ParametricWordAlignmentBands
public meta import MathlibExt.Combinatorics.Words.ParametricWordAlignmentBands

import Mathlib.Tactic.NormNum

open AlignBand
#guard (2,2) ∈ spectrum [false,true] [true,false]
#guard (1,0) ∈ spectrum [false,true] [true,false]
#guard (2,0) ∉ spectrum [false,true] [true,false]
#guard (spectrum ([] : List Bool) [false,true]) == {(0,0)}
#guard spectrum [false] [true] == {(0,0),(1,1)}
example : (1:Rat)+0*(2-2*1)>0+0*(2-2*0) := by norm_num
example : (1:Rat)+(1/2)*(2-2*1)=0+(1/2)*(2-2*0) := by norm_num
