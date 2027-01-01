/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.BPPSubsetPSPACE
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Tests for BPP in PSPACE

The test verifier flips two coins. It answers with the first bit of the input, but gives the wrong
answer when both coins are true, so it errs with probability `1 / 4` on every input. The
polynomial-space machine for the language of the strings that start with a true bit must never err:
it rejects the empty string and a string that starts with a false bit, and accepts one that starts
with a true bit.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE.Tests

open Turing Cslib.Complexity Cslib.Complexity.Classes
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private def first (x : List Bool) : Bool := x.headD false

private def noisy (q : List Bool × List Bool) : Bool :=
  first q.1 ^^ (first q.2 && first q.2.tail)

private theorem noisy_polyTime : IsPolyTime noisy := by
  have h : PolyRaw first := .of_bits (polyHead polyId)
  have ht : PolyRaw fun x : List Bool => x.tail := .of_bits polyTail
  exact (PolyRaw.boolOp xor (PolyRaw.fst.comp h)
    (.boolOp and (PolyRaw.snd.comp h) ((PolyRaw.snd.comp ht).comp h))).isPolyTime

-- The verifier accepts three of the four coin strings on yes-instances and one on no-instances.
private theorem ncard_noisy (x : List Bool) :
    {r : Fin 2 → Bool | noisy (x, List.ofFn r) = true}.ncard = if first x then 3 else 1 := by
  rw [Set.ncard_eq_toFinset_card']
  simp only [noisy, List.ofFn_succ, List.ofFn_zero]
  cases first x <;> decide

private theorem first_mem : first ∈ BPP := by
  refine ⟨.C 2, noisy, noisy_polyTime, fun x => ?_⟩
  rw [Polynomial.eval_C, ncard_noisy]
  cases first x <;> decide

example : ∃ (d c₁ c₂ k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S),
    Cslib.Turing.MultiTapeTM.SpaceBoundedBy tm (fun n => c₁ * n ^ d + c₂) ∧
      tm.Computes [] [false] ∧ tm.Computes [false, true] [false] ∧
        tm.Computes [true, false] [true] := by
  obtain ⟨d, h⟩ := Set.mem_iUnion.mp (bpp_subset_pspace first_mem)
  obtain ⟨c₁, c₂, k, S, hS, tm, hd, hs, _⟩ := Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp h
  have hL (x : List Bool) : tm.Computes x [first x] := by
    convert hd x using 2
    by_cases hx : first x = true <;> simp [MultiTapeTM.indicator, langOf, hx]
  exact ⟨d, c₁, c₂, k, S, hS, tm, hs, hL [], hL [false, true], hL [true, false]⟩

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE.Tests
