/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MatrixCoverNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MATRIX COVER -/

namespace CSLibExtTest.Complexity.NPComplete.MatrixCoverNPComplete

open MetaMathlibExt.Complexity.NPComplete.MatrixCover

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete matrixCoverDec :=
  matrixCover_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete matrixCoverDec :=
  matrixCover_npComplete

-- Membership in NP and NP-hardness.
example : matrixCoverDec ∈ Cslib.Complexity.NP :=
  matrixCover_npComplete.1

example : Cslib.Complexity.NPHard matrixCoverDec :=
  matrixCover_npComplete.2

-- SAT reduces to MATRIX COVER through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec matrixCoverDec :=
  matrixCover_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MatrixCoverNPComplete
