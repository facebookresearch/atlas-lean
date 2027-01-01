/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BanksWinnerMemNP

/-!
# BANKS WINNER belongs to NP: tests

The theorem in the form stated for the problem; the check on the cyclic tournament on three
vertices, which passes with the maximal transitive set `{0, 1}` and fails with a set that is not
maximal or not transitive and with a vertex list that misses a vertex; the verifier that NP
membership provides, on that tournament and on a transitive tournament whose candidate is its
bottom vertex; and raw lists that write one arc, or one vertex, in two ways, which decode to the
same value and which `nodupRaw` counts as repeated.
-/

namespace CSLibExtTest.Complexity.NPComplete.BanksWinnerMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.BanksWinner
open Cslib.Complexity.PolynomialEncoding

-- The theorem, in the form stated for the problem.
example : banksWinnerDec ∈ Cslib.Complexity.NP :=
  banksWinner_mem_NP

-- The cyclic tournament `0 → 1 → 2 → 0`, with candidate `0`.
private abbrev cyclic : BanksWinnerInstance := (3, [(0, 1), (1, 2), (2, 0)], 0)

-- `{0, 1}` is a maximal transitive set with top vertex `0`: the check passes.
example : check cyclic ([0, 1, 2], [0, 1]) = true := by
  decide

-- `{0}` is transitive but not maximal, `{0, 1, 2}` is not transitive, and the vertex lists
-- `[0, 1, 1]` and `[0, 1]` miss the vertex `2`: the check fails.
example : check cyclic ([0, 1, 2], [0]) = false := by
  decide

example : check cyclic ([0, 1, 2], [0, 1, 2]) = false := by
  decide

example : check cyclic ([0, 1, 1], [0, 1]) = false := by
  decide

example : check cyclic ([0, 1], [0, 1]) = false := by
  decide

-- So the problem accepts the cyclic tournament.
private theorem cyclic_accepted : banksWinnerDec (bitEncode cyclic) = true := by
  have h := check_sound (i := cyclic) (T := ([0, 1, 2], [0, 1])) (by decide)
  simp [banksWinnerDec, bitDecode_bitEncode, h]

-- The transitive tournament `0 → 1`, `0 → 2`, `1 → 2`, with the bottom vertex `2` as candidate:
-- the only maximal transitive set is the whole vertex set, whose top vertex is `0`.
private abbrev transitive : BanksWinnerInstance := (3, [(0, 1), (0, 2), (1, 2)], 2)

-- Deciding the unfolded feasibility needs a larger instance search than the default allows.
set_option synthInstance.maxSize 8192 in
private theorem transitive_rejected : banksWinnerDec (bitEncode transitive) = false := by
  have hf : ¬ BanksWinnerFeasible transitive := by
    simp only [BanksWinnerFeasible, Maximal, IsTransitiveSet, Dominates]
    decide
  simp [banksWinnerDec, bitDecode_bitEncode, hf]

-- The verifier that NP membership provides accepts some short certificate for the cyclic
-- tournament and rejects every short certificate for the transitive one.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode cyclic).length ∧
      R (bitEncode cyclic, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode transitive).length →
      R (bitEncode transitive, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := banksWinner_mem_NP
  refine ⟨p, R, hR, (h _).mp cyclic_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode transitive, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [transitive_rejected] at ha
    contradiction

-- The arc `(1, 2)` written twice: once with the canonical code `[false, true]` of `2`, and once
-- with the code `[false]`, which decodes to `2` as well.
private def rawArcs : List Bool :=
  delimit (delimit [true] ++ [false, true]) ++ delimit (delimit [true] ++ [false])

example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by
  decide

private theorem decode_rawArcs :
    bitDecode (α := List (ℕ × ℕ)) rawArcs = some [(1, 2), (1, 2)] := by
  decide +kernel

-- The two frames differ as bit strings, so the multiplicity check passes on them; `nodupRaw`, which
-- runs it on their canonical codes, fails, as the decoded arc list repeats an arc.
example : FrameCount.countCheck false rawArcs [true, true] = true := by
  decide +kernel

example : nodupRaw false rawArcs = false := by
  rw [nodupRaw_pair decode_rawArcs]
  decide

-- The cyclic tournament with the arc `(1, 2)` repeated in that way is a no-instance, and the check
-- fails on its decoded value even with the certificate that passes for the cyclic tournament.
private def rawRepeated : List Bool :=
  delimit (encodeNat 3) ++ delimit (bitEncode ([(0, 1), (2, 0)] : List (ℕ × ℕ)) ++ rawArcs) ++
    encodeNat 0

private theorem decode_rawRepeated : bitDecode (α := BanksWinnerInstance) rawRepeated =
    some (3, [(0, 1), (2, 0), (1, 2), (1, 2)], 0) := by
  decide +kernel

example : banksWinnerDec rawRepeated = false := by
  simp [banksWinnerDec, decode_rawRepeated, WellFormed]

example : check (3, [(0, 1), (2, 0), (1, 2), (1, 2)], 0) ([0, 1, 2], [0, 1]) = false := by
  decide

-- A vertex list that writes `2` in two ways and leaves out `1`: its three raw frames differ, so
-- the multiplicity check passes on them, but `nodupRaw` fails, and so does the check on the decoded
-- vertex list.
private def rawVertices : List Bool := delimit [false, true] ++ delimit [false] ++ delimit []

private theorem decode_rawVertices : bitDecode (α := List ℕ) rawVertices = some [2, 2, 0] := by
  decide +kernel

example : FrameCount.countCheck false rawVertices [true, true] = true := by
  decide +kernel

example : nodupRaw true rawVertices = false := by
  rw [nodupRaw_nat decode_rawVertices]
  decide

example : check cyclic ([2, 2, 0], [0, 1]) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.BanksWinnerMemNP
