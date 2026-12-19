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

/-- **SUBSET-SUM instance of a binary addition.** For bit strings `a`, `b` and `c`,
`sumInstance a b c` is the SUBSET-SUM instance with numbers `decodeNat a` and `decodeNat b` and
target `decodeNat c`: the canonical codes `normalizeNat c`, `normalizeNat a` and `normalizeNat b`,
each made self-delimiting, in this order.

Source: derived here. -/
def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

/-- **The SUBSET-SUM verifier decides a binary addition.** For all bit strings `a`, `b` and `c`,
`ssCheck (sumInstance a b c) [true, true] = decide (decodeNat a + decodeNat b = decodeNat c)`.

Source: derived here. -/
theorem ssCheck_sumInstance (a b c : List Bool) :
    ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, ssCheck_encode]
  simp [pick]

/-- **Testing a binary addition is polynomial-time.** If `a`, `b` and `c` are polynomial-time maps
on bit strings, then so is the test
`s ↦ decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))`.

Source: derived here. -/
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
