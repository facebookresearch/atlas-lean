/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTCDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.FOTC

open MetaMathlibExt.BitstringEncoding

-- Edge lookup on in-bounds and out-of-bounds positions.
example : tcEdge (2, [false, true, false, false]) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  simp [tcEdge]

example : ¬ tcEdge (2, [false, true, false, false]) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  simp [tcEdge]

example : ¬ tcEdge (2, []) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  simp [tcEdge]

-- Base interpretation: symbol 0 is `<`, symbol 1 is `tcEdge`, wrong arity and symbols >= 2 are `False`.
example : tcBase (2, [false, true, false, false]) 0 [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  simp [tcBase]

example : ¬ tcBase (2, [false, true, false, false]) 0 [⟨1, by omega⟩, ⟨0, by omega⟩] := by
  simp [tcBase]

example : ¬ tcBase (2, [false, true, false, false]) 0 [⟨0, by omega⟩] := by
  simp [tcBase]

example : tcBase (2, [false, true, false, false]) 1 [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  simp [tcBase, tcEdge]

example : ¬ tcBase (2, [false, true, false, false]) 2 [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  simp [tcBase]

-- Degenerate `.tc` cases: mismatched tuple lengths yield `False`, arity 0 yields `True`.
example (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (φ : TCFO) :
    ¬ tcEval G ρ (tcBase G) (.tc φ [0] [0, 1]) := by
  simp [tcEval]

example (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (φ : TCFO) :
    tcEval G ρ (tcBase G) (.tc φ [] []) := by
  simp only [tcEval, List.length_nil, ↓reduceDIte]
  exact Relation.ReflTransGen.refl

-- Parameterized transitive closure example: detour 1 -> 0 -> 2 through outer variable 0.
example :
    let G : TCOrderedGraph :=
      (3, [false, false, true,
           true,  false, false,
           false, false, false])
    let ρ : ℕ → Fin 3 := fun
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1, by omega⟩
      | _ => ⟨2, by omega⟩
    tcEval G ρ (tcBase G) tcParamExample := by
  intro G ρ
  simp only [tcParamExample, tcEval, List.length_singleton, ↓reduceDIte]
  apply Relation.ReflTransGen.single
  right
  constructor
  · simp [tcBase, tcEdge, G, ρ]
  · simp [tcBase, tcEdge, G, ρ]

-- Pair transitive closure example: simultaneous 2-step move (0, 1) -> (1, 2) -> (2, 0).
example :
    let G : TCOrderedGraph :=
      (3, [false, true,  false,
           false, false, true,
           true,  false, false])
    let ρ : ℕ → Fin 3 := fun
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1, by omega⟩
      | 2 => ⟨2, by omega⟩
      | _ => ⟨0, by omega⟩
    tcEval G ρ (tcBase G) tcPairExample := by
  intro G ρ
  simp only [tcPairExample, tcEval, List.length_cons, List.length_nil, ↓reduceDIte]
  let mid : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  refine Relation.ReflTransGen.head (b := mid) ?_ (Relation.ReflTransGen.single ?_)
  · constructor <;> simp [tcBase, tcEdge, G, ρ, mid]
  · constructor <;> simp [tcBase, tcEdge, G, ρ, mid]

-- Satisfaction on 1-vertex graphs with and without a self-loop.
example : tcSat (1, [true]) (by omega) (.rel 1 [0, 0]) := by
  simp [tcSat, tcEval, tcBase, tcEdge]

example : ¬ tcSat (1, [false]) (by omega) (.rel 1 [0, 0]) := by
  simp [tcSat, tcEval, tcBase, tcEdge]

-- Canonical encodings: empty graph, valid 2-vertex graph, malformed bitstring, wrong table length,
-- and non-canonical binary natural-number payload decoding to 2.
example : tcEncodings {(0, [])} (bitEncode ((0, []) : TCOrderedGraph)) = true := by
  simp only [tcEncodings, decide_eq_true_eq]
  exact ⟨(0, []), Set.mem_singleton _, bitDecode_bitEncode _, rfl⟩

example : tcEncodings {(2, [false])} (bitEncode ((2, [false]) : TCOrderedGraph)) = false := by
  simp only [tcEncodings, decide_eq_false_iff_not]
  rintro ⟨G, -, hdec, hlen⟩
  rw [bitDecode_bitEncode] at hdec
  cases hdec
  simp at hlen

example : tcEncodings Set.univ [] = false := by
  simp only [tcEncodings, decide_eq_false_iff_not]
  rintro ⟨G, -, hdec, -⟩
  have : bitDecode (α := TCOrderedGraph) [] = none := rfl
  simp [this] at hdec

example :
    let T : List Bool := [false, true, false, false]
    tcEncodings {(2, T)} (delimit [false] ++ bitEncode T) = true := by
  intro T
  simp only [tcEncodings, decide_eq_true_eq]
  refine ⟨(2, T), Set.mem_singleton _, ?_, rfl⟩
  have h1 : bitDecode (α := ℕ) [false] = some 2 := rfl
  have h2 : bitDecode (α := List Bool) (bitEncode T) = some T := bitDecode_bitEncode T
  show (match undelimit (delimit [false] ++ bitEncode T) with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := ℕ) block, bitDecode (α := List Bool) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = some (2, T)
  simp [undelimit_delimit, h1, h2]

-- Definability example: graphs with n = 0 or a self-loop at vertex 0.
example : tcDefinable {G : TCOrderedGraph | G.1 = 0 ∨ ∃ h : 0 < G.1, tcEdge G ⟨0, h⟩ ⟨0, h⟩} := by
  refine ⟨.rel 1 [0, 0], true, fun G _ => ?_⟩
  by_cases h : 0 < G.1
  · simp [h, Nat.ne_of_gt h, tcSat, tcEval, tcBase]
  · have h0 : G.1 = 0 := by omega
    simp [h0]

end MetaMathlibExt.Complexity.KeyTheorems.FOTC
