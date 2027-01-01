/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTime

/-!
# Tests for the polynomial running time of Shamir's verifier for TQBF

* The unary pieces: prime choice, writing bits, operator codes, the well-formedness test.
* The statements `isPolyTime_tqbfVmsg`, `isPolyTime_tqbfVdec` and `tqbfDec_mem_IP`.
-/

open Cslib.Complexity.TQBFProtocol Cslib.Complexity.QBFArithmetization
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete
open MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal (natToBits)

example : (List.replicate 3 ()).foldl (fun st (_ : Unit) => bitStep st)
    (List.replicate 6 (), []) = (List.replicate 0 (), natToBits 3 6) := by
  rw [bitStep_foldl]
  rfl

example : opCode 2 (.ex 5) = (false, true, [(), ()]) := rfl

example : opCode 2 (.lin 1) = (true, false, [()]) := rfl

-- The prefix `∃ x₁ ∀ x₀` with the clause `x₀` is well formed; a repeated variable is not.
example : wellFormedB [(true, 1), (false, 0)] [[(0, true)]] = true := by decide

example : wellFormedB [(true, 1), (false, 1)] [[(0, true)]] = false := by decide

example : wellFormedB [(true, 1), (false, 1)] [[(0, true)]] =
    wellFormed [(true, 1), (false, 1)] [[(0, true)]] := wellFormedB_eq _ _

example : IsPolyTime tqbfVmsg := isPolyTime_tqbfVmsg

example : IsPolyTime tqbfVdec := isPolyTime_tqbfVdec

example : tqbfDec ∈ IP := tqbfDec_mem_IP
