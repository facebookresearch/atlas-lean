/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocol

/-!
# Tests for Shamir's interactive proof for TQBF

* Binary numbers of explicit width and their round trip through `encodeChunks`/`readChunks`.
* Trial division and the choice of the prime.
* Arithmetic mod `p` and the verifier's run on the empty prefix and the empty formula.
* The verifier rejects an input that does not decode.
* The statement of `tqbfDec_mem_IP_of_isPolyTime`.
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocolTests

open Cslib.Complexity.TQBFProtocol MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Recursive (bitsVal)
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal (natToBits)

-- `6 = 0b110`, written least significant bit first in five bits.
example : natToBits 5 6 = [false, true, true, false, false] := by decide

example : bitsVal [false, true, true] = 6 := by decide

example : readChunks 3 2 (encodeChunks 3 [5, 2]) = [5, 2] := by decide

-- Numbers wider than the chunk width are reduced mod `2 ^ w`.
example : readChunks 2 1 (encodeChunks 2 [6]) = [2] := by decide

example : isPrimeTD 7 = true := by decide

example : isPrimeTD 9 = false := by decide

-- The least prime in `[8, 16]`.
example : choosePrime 8 = 11 := by decide

example : subMod 7 2 5 = 4 := by decide

-- `1 + 2 * 3 = 7 ≡ 0 (mod 7)`.
example : hornerNat 7 [1, 2] 3 = 0 := by decide

-- With no operators and the empty formula (value `1`), the claim `1` is accepted and `0` is not.
example : runNat 7 [] [] [] 1 [] [] = true := by decide

example : runNat 7 [] [] [] 0 [] [] = false := by decide

-- The empty input does not decode, so the verifier rejects.
example : tqbfVdec ([], [], []) = false := by decide

example : tqbfVmsg ([], [true], [[], []]) = [] := by decide

example (hmsg : IsPolyTime tqbfVmsg) (hdec : IsPolyTime tqbfVdec)
    (hρ : IsPolyTime fun x => List.replicate (tqbfRounds x) false)
    (hσ : IsPolyTime fun x => List.replicate (tqbfCoins x) false)
    (hκ : IsPolyTime fun x => List.replicate (tqbfCap x) false) :
    MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete.tqbfDec ∈
      Cslib.Complexity.Classes.IP :=
  tqbfDec_mem_IP_of_isPolyTime hmsg hdec hρ hσ hκ

end Cslib.Complexity.TQBFProtocolTests
