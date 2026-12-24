/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcSimpleMaxCutCircularArcMemNP

/-!
# SIMPLE MAX CUT for circular-arc graphs NP membership tests

The tests decide the four-cycle with bound four, a circular-arc graph that is not an interval
graph and whose arcs must wrap around the circle; an edge next to a huge binary number of isolated
vertices; malformed instances with bound zero, with a self-loop and with an edge listed in both
orientations; and an undecodable bit string. They also extract the verifier that NP membership
provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCircularArcMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc

-- The four-cycle `0 - 1 - 2 - 3 - 0` with bound `4`: vertex `v < 3` is the arc `[v, v + 1]` of a
-- circle of four points, vertex `3` the wrapping arc from `3` to `0`, and the sides `{0, 2}` and
-- `{1, 3}` cut all four edges.
private def c4 : MaxCut.MaxCutInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4)

private def c4Arc (v : Fin 4) : ℕ × ℕ := if v.val = 3 then (3, 0) else (v.val, v.val + 1)

private theorem c4_accepted : simpleMaxCutCircularArcDec (bitEncode c4) = true := by
  simp only [simpleMaxCutCircularArcDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold MaxCut.WellFormed c4; decide, ⟨4, c4Arc, ?_, ?_⟩, by decide⟩,
    ⟨{0, 2}, by decide, c4.2.1, List.Sublist.refl _, le_refl _, by decide⟩⟩
  · unfold c4Arc c4
    decide
  · simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      CircularArcColoring.OnArc]
    unfold c4Arc c4
    decide

-- The edge `0 - 1` among `2 ^ 40` vertices with bound `1`: `0` and `1` are the arcs `[0, 1]`
-- and `[1, 2]`, and every other vertex `v` is the point `v + 1`.
private def far (v : Fin (2 ^ 40)) : ℕ × ℕ :=
  if v.val = 0 then (0, 1) else if v.val = 1 then (1, 2) else (v.val + 1, v.val + 1)

example : simpleMaxCutCircularArcDec
    (bitEncode ((2 ^ 40, [(0, 1)], 1) : MaxCut.MaxCutInstance)) = true := by
  simp only [simpleMaxCutCircularArcDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [MaxCut.WellFormed], ⟨2 ^ 40 + 2, far, fun v => ?_, fun u v huv => ?_⟩,
    by decide⟩, ⟨{0}, by simp, [(0, 1)], List.Sublist.refl _, le_refl _, by simp⟩⟩
  · have := v.isLt
    unfold far
    split_ifs <;> simp <;> omega
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hu := u.isLt
    have hv := v.isLt
    simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      ne_eq, huv, not_false_eq_true, true_and, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · refine ⟨1, by omega, ?_, ?_⟩ <;> simp [far, CircularArcColoring.OnArc, h₁, h₂]
      · refine ⟨1, by omega, ?_, ?_⟩ <;> simp [far, CircularArcColoring.OnArc, h₁, h₂]
    · rintro ⟨p, -, h₁, h₂⟩
      unfold far CircularArcColoring.OnArc at h₁ h₂
      split_ifs at h₁ h₂ <;> simp only at h₁ h₂ <;> omega

-- A bound of zero makes the instance malformed.
private def zeroBound : MaxCut.MaxCutInstance := (2, [(0, 1)], 0)

private theorem zeroBound_rejected : simpleMaxCutCircularArcDec (bitEncode zeroBound) = false := by
  simp [simpleMaxCutCircularArcDec, zeroBound, WellFormed]

-- A self-loop makes the instance malformed.
example : simpleMaxCutCircularArcDec
    (bitEncode ((2, [(1, 1)], 1) : MaxCut.MaxCutInstance)) = false := by
  simp [simpleMaxCutCircularArcDec, WellFormed, MaxCut.WellFormed]

-- An edge listed in both orientations makes the instance malformed.
example : simpleMaxCutCircularArcDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : MaxCut.MaxCutInstance)) = false := by
  simp [simpleMaxCutCircularArcDec, WellFormed, MaxCut.WellFormed]

-- An undecodable bit string is rejected.
example : simpleMaxCutCircularArcDec [true] = false := by
  have hd : bitDecode (α := MaxCut.MaxCutInstance) [true] = none := rfl
  simp [simpleMaxCutCircularArcDec, hd]

-- The verifier accepts a short certificate for the four-cycle and none for a malformed instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode c4).length ∧ R (bitEncode c4, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeroBound).length →
      R (bitEncode zeroBound, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := simpleMaxCutCircularArc_mem_NP
  refine ⟨p, R, hR, (h _).mp c4_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode zeroBound, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [zeroBound_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCircularArcMemNP
