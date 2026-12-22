/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PACKING SQUARES INTO A SQUARE -/

namespace CSLibExtTest.Complexity.NPComplete.PackingSquaresIntoSquareNPComplete

open MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete packingSquaresIntoSquareDec :=
  packingSquaresIntoSquare_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete packingSquaresIntoSquareDec :=
  packingSquaresIntoSquare_npComplete

-- Membership in NP and NP-hardness.
example : packingSquaresIntoSquareDec ∈ Cslib.Complexity.NP :=
  packingSquaresIntoSquare_npComplete.1

example : Cslib.Complexity.NPHard packingSquaresIntoSquareDec :=
  packingSquaresIntoSquare_npComplete.2

-- SAT reduces to PACKING SQUARES INTO A SQUARE through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec packingSquaresIntoSquareDec :=
  packingSquaresIntoSquare_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PackingSquaresIntoSquareNPComplete
