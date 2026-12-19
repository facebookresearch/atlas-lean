/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Polynomial-time binary addition test via the SUBSET-SUM verifier

Tests `decodeNat (a s) + decodeNat (b s) = decodeNat (c s)` in polynomial time by normalizing the
three binary payloads and delegating to `Cslib.Complexity.Karp.SSVerify.ssCheck` with the mask
`[true, true]`.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.SSVerify

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The SUBSET-SUM instance with numbers `a` and `b` and target `c`, each normalized before framing.
def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

-- Checking `sumInstance a b c` with mask `[true, true]` decides `decodeNat a + decodeNat b =
-- decodeNat c`.
theorem ssCheck_sumInstance (a b c : List Bool) :
    ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, ssCheck_encode]
  simp [pick]

-- Testing `decodeNat (a s) + decodeNat (b s) = decodeNat (c s)` is polynomial-time whenever `a`,
-- `b`, and `c` are polynomial-time.
theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  have h := (polyPair hs (polyConst [true, true])).comp isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => ssCheck (sumInstance (a s) (b s) (c s)) [true, true] :=
    funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

end Cslib.Complexity.Karp.SSVerify
