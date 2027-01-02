/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TetravexNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of TETRAVEX -/

namespace CSLibExtTest.Complexity.NPComplete.TetravexNPComplete

open MetaMathlibExt.Complexity.NPComplete.Tetravex

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete tetravexDec :=
  tetravex_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete tetravexDec :=
  tetravex_npComplete

-- Membership in NP and NP-hardness.
example : tetravexDec ∈ Cslib.Complexity.NP :=
  tetravex_npComplete.1

example : Cslib.Complexity.NPHard tetravexDec :=
  tetravex_npComplete.2

-- SAT reduces to TETRAVEX through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec tetravexDec :=
  tetravex_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.TetravexNPComplete
