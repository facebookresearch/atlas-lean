/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1

/-!
# Tests for signed inversion sequences in class C4

The four counts at length four are obtained from all four conjuncts of the class C4 theorem.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C4).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1

open MetaMathlibExt

example :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} 4 = 48 ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.eq, false, true⟩} 4 = 48 ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, true⟩, ⟨.eq, false, true⟩} 4 = 48 ∧
    signedInvAvoidCount {⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, true⟩, ⟨.eq, false, true⟩} 4 = 48 := by
  obtain ⟨h12, h23, h34, hcount⟩ := signedInvSeq_wilf_and_gf_b0b1_b0b0_b00_0b1
  have h1 : signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} 4 = 48 := by
    simpa [Nat.factorial] using hcount 3
  have h2 := (congrFun h12 4).symm.trans h1
  have h3 := (congrFun h23 4).symm.trans h2
  exact ⟨h1, h2, h3, (congrFun h34 4).symm.trans h3⟩

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1
