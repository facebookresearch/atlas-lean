/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Nondango
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of NONDANGO -/

open MetaMathlibExt.Complexity.NPComplete.Nondango

example : Cslib.Complexity.NPComplete nondangoDec := nondango_npComplete

example : nondangoDec ∈ MetaMathlibExt.ComplexityTheory.NP := nondango_npComplete.1

example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec nondangoDec :=
  nondango_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
