/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedRuralPostmanMemNP

/-!
# DIRECTED RURAL POSTMAN belongs to NP: tests

The theorem in the form stated for the problem; the verifier that NP membership provides, on a
yes-instance and a no-instance; the shortening of a walk that goes three times around a cycle;
and well-formedness, which excludes two arcs with the same pair also when the input writes their
tails in two different ways.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedRuralPostmanMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman

-- The theorem, in the form stated for the problem.
example : directedRuralPostmanDec ∈ Cslib.Complexity.NP :=
  directedRuralPostman_mem_NP

-- Two opposite unit arcs `0 → 1 → 0`, the required arc `(0, 1)` and the bound `2`.
private def twoCycle : DirectedRuralPostmanInstance := (2, [(0, 1, 1), (1, 0, 1)], [(0, 1)], 2)

private theorem twoCycle_accepted : directedRuralPostmanDec (bitEncode twoCycle) = true := by
  simp only [directedRuralPostmanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold twoCycle WellFormed; decide, [0, 1], ?_⟩
  unfold twoCycle arc
  decide

-- A single arc `0 → 1` and no way back: no closed walk traverses it.
private def oneArc : DirectedRuralPostmanInstance := (2, [(0, 1, 1)], [(0, 1)], 5)

private theorem oneArc_rejected : directedRuralPostmanDec (bitEncode oneArc) = false := by
  simp only [directedRuralPostmanDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, walk, hlt, hchain, hclose, hreq, -⟩
  have h0 : ∀ j ∈ walk, j = 0 := fun j hj => by simpa [oneArc] using hlt j hj
  match walk, h0, hchain, hclose, hreq with
  | [], _, _, _, hreq =>
    obtain ⟨j, hj, -⟩ := hreq (0, 1) (by simp [oneArc])
    simp at hj
  | [j], h0, _, hclose, _ =>
    rw [h0 j (by simp)] at hclose
    simp [oneArc, arc] at hclose
  | j :: k :: rest, h0, hchain, _, _ =>
    rw [h0 j (by simp), h0 k (by simp)] at hchain
    simp [oneArc, arc] at hchain

-- The verifier that NP membership provides accepts some short certificate for `twoCycle` and
-- none for `oneArc`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoCycle).length ∧
      R (bitEncode twoCycle, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneArc).length →
      R (bitEncode oneArc, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := directedRuralPostman_mem_NP
  refine ⟨p, R, hR, (h _).mp twoCycle_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode oneArc, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneArc_rejected] at ha
    contradiction

-- Three times around the two-cycle, with bound `6`, shortens to a walk of at most
-- `|A| (k + 1) = 4` arcs.
example : ∃ w, Qualifies (2, [(0, 1, 1), (1, 0, 1)], [(0, 1)], 6) w ∧ w.length ≤ 4 :=
  exists_short_qualifies _ [0, 1, 0, 1, 0, 1] le_rfl (by unfold Qualifies arc; decide)

-- An arc with tail `2`, head `0` and length `l`, with the tail written as the bits `t`.
private def rawArc (t : List Bool) (l : ℕ) : List Bool :=
  delimit t ++ (delimit (encodeNat 0) ++ encodeNat l)

-- Three vertices, the arcs `2 → 0` of lengths `1` and `4`, no required arc and the bound `1`;
-- the first arc writes its tail `2` as `[false]`, the second as its canonical code
-- `[false, true]`.
private def rawTwice : List Bool :=
  delimit (encodeNat 3) ++ (delimit (delimit (rawArc [false] 1) ++ delimit (rawArc [false, true] 4))
    ++ (delimit [] ++ encodeNat 1))

example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by decide

private theorem decode_rawTwice : bitDecode (α := DirectedRuralPostmanInstance) rawTwice =
    some (3, [(2, 0, 1), (2, 0, 4)], [], 1) := by
  decide +kernel

-- The two ways of writing `2` count as the same tail, and the instance is rejected.
example : directedRuralPostmanDec rawTwice = false := by
  simp [directedRuralPostmanDec, decode_rawTwice, WellFormed]

-- With the head of the second arc changed to `1`, the instance is well formed.
example : bitDecode (α := DirectedRuralPostmanInstance) (delimit (encodeNat 3) ++
    (delimit (delimit (rawArc [false] 1) ++
      delimit (delimit [false, true] ++ (delimit (encodeNat 1) ++ encodeNat 4))) ++
        (delimit [] ++ encodeNat 1))) = some (3, [(2, 0, 1), (2, 1, 4)], [], 1) := by
  decide +kernel

example : WellFormed (3, [(2, 0, 1), (2, 1, 4)], [], 1) := by
  unfold WellFormed
  decide

end CSLibExtTest.Complexity.NPComplete.DirectedRuralPostmanMemNP
