/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShakashakaHardness
import CSLibExt.Complexity.NPComplete.ShakashakaMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction from SAT to SHAKASHAKA -/

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.Shakashaka

example : PolyManyOneRed satDec shakashakaDec := satDec_polyManyOneRed_shakashaka

-- With its membership in NP, SHAKASHAKA is NP-complete.
example : NPComplete shakashakaDec :=
  .mk shakashaka_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_shakashaka)
