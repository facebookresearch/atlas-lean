/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example : orientalHouseDec ∈ MetaMathlibExt.ComplexityTheory.NP := orientalHouse_npComplete.1

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (h : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.CookLevin.PolyManyOneRed L orientalHouseDec := orientalHouse_npComplete.2 L h
