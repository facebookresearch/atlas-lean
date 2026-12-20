/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
public meta import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap

/-! # Veto-to-MULTIPLE-KNAPSACK map and instance checker: executable checks and consumer shapes -/

@[expose] public section

open Cslib.Complexity.Karp.VetoManipulation Cslib.Complexity.Karp.ManipulationInstance
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding Computability

-- These checks use only the exported results: `instanceValid`, `vetoMKMap` and the generic codec.

/-- The instance type of the three-candidate manipulation problems. -/
private abbrev Inst := List (List ℕ × ℕ) × List ℕ × ℕ

/-- The MULTIPLE KNAPSACK instance type. -/
private abbrev MK := List (ℕ × ℕ) × List ℕ × ℕ

/-- Short number payloads, false-ended (noncanonical) ones included. -/
private def payloads : List (List Bool) :=
  [[], [true], [false], [false, true], [true, false], [true, true], [false, false],
    [false, true, false], [true, false, true]]

/-- A raw encoded instance with one vote: ranking entry payloads `es`, vote weight payload `w`,
manipulator weight payloads `ts` and preferred-candidate payload `pb`. -/
private def rawInst (es : List (List Bool)) (w : List Bool) (ts : List (List Bool))
    (pb : List Bool) : List Bool :=
  delimit (delimit (delimit (es.map delimit).flatten ++ w)) ++
    (delimit (ts.map delimit).flatten ++ pb)

/-- Validity read off the decoded tuple, as `instanceValid_eq_true_iff` states it. -/
private def specValid (x : List Bool) : Bool :=
  match bitDecode (α := Inst) x with
  | some (S, _, p) => S.all (fun v => decide (v.1.Perm [0, 1, 2])) && decide (p < 3)
  | none => false

/-- The decoded output that `vetoMKMap_of_valid` states, computed from the decoded tuple. -/
private def specMK (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) : MK :=
  let V := fun c => (S.map fun b => if b.1.getLast? = some c then b.2 else 0).sum
  let v := V p
  let e₁ := V (if p = 0 then 1 else 0)
  let e₂ := V (if p = 2 then 1 else 2)
  (ws.map (·, 1) ++
      [(v + 1 + (ws.sum + e₁ + e₂ + 1), 1), (v + 1 + 2 * (ws.sum + e₁ + e₂ + 1), 1)],
    [ws.sum + e₂ + (ws.sum + e₁ + e₂ + 1), ws.sum + e₁ + 2 * (ws.sum + e₁ + e₂ + 1)],
    ws.length + 2)

/-- One raw input agrees with the exported statements: `instanceValid` is the decoded-tuple test,
a valid input maps to `specMK` of its decoded tuple, and any other input maps to the canonical
bytes of the no-instance. -/
private def agrees (x : List Bool) : Bool :=
  instanceValid x == specValid x &&
    match bitDecode (α := Inst) x with
    | some (S, ws, p) =>
      if specValid x then bitDecode (α := MK) (vetoMKMap x) == some (specMK S ws p)
      else vetoMKMap x == bitEncode (([], [], 1) : MK)
    | none => vetoMKMap x == bitEncode (([], [], 1) : MK)

/-- Every ranking of three entries and every preferred candidate drawn from `payloads`. -/
private def grid3 : List (List Bool) :=
  payloads.flatMap fun a => payloads.flatMap fun b => payloads.flatMap fun c =>
    payloads.map fun pb => rawInst [a, b, c] [true, false] [[true], [false, true]] pb

/-- Rankings of two and four entries, which are never valid. -/
private def gridLen : List (List Bool) :=
  (payloads.take 4).flatMap fun a => (payloads.take 4).flatMap fun b =>
    [rawInst [a, b] [true] [[true]] [true],
      rawInst [a, b, [], [true]] [true] [[true]] [true]]

-- The classifier inside the validity test reads every short payload as the decoder does,
-- false-ended ones included: exported behavior agrees with the decoded-tuple statements on
-- 6561 raw one-vote instances and 32 instances with short or long rankings.
#guard grid3.all agrees
#guard gridLen.all agrees
-- The payloads decode to `0, 1, 2, 2, 5, 3, 4, 10, 5`: the valid rankings are the `3! * 2`
-- orders of `[]`, `[true]` and one of the two payloads of `2`, and four payloads give `p < 3`.
#guard (grid3.filter specValid).length == 48
#guard !gridLen.any specValid

-- Validity: well-formed instances pass; a non-ranking vote, `p = 3`, a repeated entry, a short
-- ranking, and a truncated string fail.
#guard instanceValid (bitEncode (([([0, 1, 2], 3), ([2, 0, 1], 5)], [1, 4], 1) : Inst))
#guard instanceValid (bitEncode (([], [], 2) : Inst))
#guard !instanceValid (bitEncode (([([0, 1, 3], 3)], [1], 1) : Inst))
#guard !instanceValid (bitEncode (([([0, 1, 2], 3)], [1], 3) : Inst))
#guard !instanceValid (bitEncode (([([0, 0, 2], 3)], [1], 1) : Inst))
#guard !instanceValid (bitEncode (([([0, 1], 3)], [1], 1) : Inst))
#guard !instanceValid ((bitEncode (([([0, 1, 2], 3)], [1], 1) : Inst)).dropLast.dropLast)
-- The preferred candidate `2` takes its own branch: one vote `0 ≻ 1 ≻ 2` of weight `3`
-- vetoes `2`, so `v = 3`, `e₁ = e₂ = 0`, `W = 1`, `M = 2`.
#guard bitDecode (α := MK) (vetoMKMap (bitEncode (([([0, 1, 2], 3)], [1], 2) : Inst))) ==
  some ([(1, 1), (6, 1), (8, 1)], [3, 5], 3)

-- The map on a well-formed instance: `p = 1`, vetoes of `0`, `1`, `2` weigh `5`, `3`, `0`;
-- `W = 5`, `M = 5 + 5 + 0 + 1 = 11`.
#guard bitDecode (α := MK) (vetoMKMap
    (bitEncode (([([0, 1, 2], 0), ([2, 0, 1], 3), ([1, 2, 0], 5)], [1, 4], 1) : Inst))) ==
  some ([(1, 1), (4, 1), (3 + 1 + 11, 1), (3 + 1 + 22, 1)], [5 + 0 + 11, 5 + 5 + 22], 4)

-- A noncanonical weight payload is read with its decoded value (`[true, false]` is `5`).
#guard bitDecode (α := MK) (vetoMKMap
    (delimit (delimit (delimit (bitEncode ([1, 2, 0] : List ℕ)) ++ [true, false])) ++
      (delimit (bitEncode ([2] : List ℕ)) ++ []))) ==
  some ([(2, 1), (5 + 1 + 3, 1), (5 + 1 + 6, 1)], [2 + 0 + 3, 2 + 0 + 6], 3)

-- Target 2 has different low- and high-opponent totals (1 and 3). Swapping them changes
-- the capacities, even though both filler items still have the same values.
#guard bitDecode (α := MK) (vetoMKMap (bitEncode
    (([([1, 2, 0], 1), ([2, 0, 1], 3), ([0, 1, 2], 2)], [5], 2) : Inst))) ==
  some ([(5, 1), (13, 1), (23, 1)], [18, 26], 3)

-- Noncanonical payloads for both a manipulator weight and the preferred candidate: the
-- map must preserve the decoded instance, not necessarily its canonical encoding.
private def noncanonicalElection : List Bool :=
  delimit [] ++ delimit (delimit [true, false]) ++ [false]

#guard bitDecode (α := Inst) noncanonicalElection == some ([], [5], 2)
#guard bitDecode (α := MK) (vetoMKMap noncanonicalElection) ==
  some ([(5, 1), (7, 1), (13, 1)], [11, 17], 3)

-- The outer frames close, but the inner list of weights ends inside a frame.
#guard !instanceValid [false, true, true, false, true]
#guard bitDecode (α := Inst) [false, true, true, false, true] == none
#guard vetoMKMap [false, true, true, false, true] == bitEncode (([], [], 1) : MK)

-- Invalid inputs go to the fixed no-instance.
#guard vetoMKMap (bitEncode (([([0, 1, 3], 3)], [1], 1) : Inst)) ==
  bitEncode (([], [], 1) : MK)
#guard vetoMKMap [true] == bitEncode (([], [], 1) : MK)

-- The preferred candidate `0` branch: one vote `1 ≻ 2 ≻ 0` of weight `4` vetoes `0`, so
-- `v = 4`, `e₁ = e₂ = 0`, `W = 2`, `M = 3`.
#guard bitDecode (α := MK) (vetoMKMap (bitEncode (([([1, 2, 0], 4)], [2], 0) : Inst))) ==
  some ([(2, 1), (8, 1), (11, 1)], [5, 8], 3)

-- The general statements, as a consumer uses them.
example : MetaMathlibExt.ComplexityTheory.IsPolyTime vetoMKMap := isPolyTime_vetoMKMap
example : MetaMathlibExt.ComplexityTheory.IsPolyTime instanceValid := isPolyTime_instanceValid

example (x : List Bool) :
    instanceValid x = true ↔ ∃ S T p, bitDecode (α := Inst) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3 :=
  instanceValid_eq_true_iff x

example {x : List Bool}
    (h : ¬ ∃ S T p, bitDecode (α := Inst) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3) :
    vetoMKMap x = bitEncode (([], [], 1) : MK) :=
  vetoMKMap_of_not_valid h

#print axioms isPolyTime_vetoMKMap
#print axioms vetoMKMap_of_valid
#print axioms vetoMKMap_of_not_valid
#print axioms isPolyTime_instanceValid
#print axioms instanceValid_eq_true_iff

end
