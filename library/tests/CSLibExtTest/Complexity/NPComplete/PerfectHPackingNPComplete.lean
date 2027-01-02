/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PerfectHPackingNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PERFECT H-PACKING -/

namespace CSLibExtTest.Complexity.NPComplete.PerfectHPackingNPComplete

open MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (perfectHPackingDec m hs) :=
  perfectHPacking_npComplete m hs hH

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    Cslib.Complexity.NPComplete (perfectHPackingDec m hs) :=
  perfectHPacking_npComplete m hs hH

-- Membership in NP and NP-hardness.
example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    perfectHPackingDec m hs ∈ Cslib.Complexity.NP :=
  (perfectHPacking_npComplete m hs hH).1

example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    Cslib.Complexity.NPHard (perfectHPackingDec m hs) :=
  (perfectHPacking_npComplete m hs hH).2

-- SAT reduces to PERFECT H-PACKING through NP-hardness.
example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (perfectHPackingDec m hs) :=
  (perfectHPacking_npComplete m hs hH).2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PerfectHPackingNPComplete
