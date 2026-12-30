/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.BoundedEval
public import CSLibExt.Computability.Complexity.USTCON.Machine.InputLength
public import CSLibExt.Computability.Complexity.USTCON.Machine.Validate
import Mathlib.Tactic

/-! # Correctness of the initial validation pass

From the initial frame of any nonempty input, local fuel $2N+4$ suffices either to reject a
malformed encoding or to install the four field spans and exact edge count. No coins are
consumed; the source and target range checks come later.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

/-- **Validated layout at walk entry.** The scanner constants are initialized, the head
is at the first bit, the input length and edge count are correct, the logical cursor is zero,
and the four outer span pairs describe the original input. -/
structure Parsed {x : List Bool} (s : Frame 48 x) : Prop where
  /-- The input head and constant registers are initialized. -/
  constants : Constants s
  /-- Register three holds the length. -/
  length : s.reg 3 = x.length
  /-- Register four holds the number of edges. -/
  count : s.reg 4 = edgeCount x
  /-- No random bit has been consumed. -/
  unused : s.used = 0
  /-- Bounds for the encoded number of vertices. -/
  vertices : HasSpan s 9 10 (vertexCountSpan x)
  /-- Bounds for the list of edges. -/
  edges : HasSpan s 11 12 (edgesSpan x)
  /-- Bounds for the source label. -/
  source : HasSpan s 13 14 (sourceSpan x)
  /-- Bounds for the target label. -/
  target : HasSpan s 15 16 (targetSpan x)
  /-- The step-clock constant is still zero before its initialization. -/
  six : s.reg 45 = 0

/-- **Prefix consisting of input measurement and validation.** These are the first three
blocks of the concrete walk's control tree. -/
def parsePrefix : Block := series [measureInput, outerFields, validateEdges]

-- On any successful outer parse, register 45 must also survive. This follows from the
-- instruction effects; it is provided explicitly by the outer-layout theorem.
private theorem singleton_reject (r : ℕ → Bool) (b : Bool) :
    parsePrefix.eval r (2 * [b].length + 4) (startFrame [b]) = some (.error false) := by
  cases b <;> rfl

/-- **Validation rejects exactly the structurally malformed inputs.** For nonempty input,
the measurement and parse prefix returns initialized field and counter registers on a
structurally valid input, and otherwise emits a rejecting verdict. Vertex label range tests
belong to the next phase. -/
theorem parsePrefix_spec {x : List Bool} (hx : x ≠ []) (r : ℕ → Bool) :
    if wellFormed x then ∃ u, parsePrefix.eval r (2*x.length+4) (startFrame x) = some (.ok u) ∧
        Parsed u
    else parsePrefix.eval r (2*x.length+4) (startFrame x) = some (.error false) := by
  by_cases enough : 2 ≤ x.length
  · let F := 2*x.length + 4
    let s := (((startFrame x).put 3 x.length).put 1 1).put 2 2
    have hcap : 2 < 2 ^ x.length.size := enough.trans_lt (Nat.lt_size_self _)
    have measure : measureInput.eval r F (startFrame x) = some (.ok s) :=
      eval_measureInput r _ rfl rfl rfl hcap (by dsimp [F]; omega)
    have cs : Constants s := by simp [Constants, s, startFrame, Frame.put, Function.update_of_ne]
    have n : s.reg 3 = x.length := by simp [s, Frame.put, Function.update_of_ne]
    have fs : x.length + 2 ≤ F := by dsimp [F]; omega
    have ho := eval_outerFields r s cs n fs
    have same : wellFormed x = (outerOK x && (List.range (edgeCount x)).all (edgeOK x)) := rfl
    rw [same]
    cases out : outerOK x with
    | false =>
      simp only [out, Bool.false_eq_true, ite_false] at ho
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      change parsePrefix.eval r F _ = _
      simp only [parsePrefix, series, Code.eval_seq, measure, thenExit, ho]
    | true =>
      simp only [out, ite_true] at ho
      obtain ⟨v, e, cv, nv, off, vn, ed, src, dst, untouched⟩ := ho
      have validated := eval_validateEdges r v cv ed fs
      simp only [Bool.true_and]
      cases edges : (List.range (edgeCount x)).all (edgeOK x) with
      | false =>
        simp only [edges, Bool.false_eq_true, ite_false] at validated
        change parsePrefix.eval r F _ = _
        simp only [parsePrefix, series, Code.eval_seq, measure, thenExit, e, validated]
      | true =>
        simp only [edges, ite_true] at validated
        obtain ⟨u, eu, keep, count⟩ := validated
        refine ⟨u, ?_, cv.transport keep (by decide) (by decide) (by decide),
          (keep.2.2 _ (by decide)).trans nv, count, keep.2.1.trans off,
          vn.transport keep (by decide) (by decide), ed.transport keep (by decide) (by decide),
          src.transport keep (by decide) (by decide), dst.transport keep (by decide) (by decide),
          (keep.2.2 45 (by decide)).trans (untouched.trans ?_)⟩
        · change parsePrefix.eval r F _ = _
          simp only [parsePrefix, series, Code.eval_seq, measure, thenExit, e, eu]
        · simp [s, Frame.put, Function.update_of_ne, startFrame]
  · obtain ⟨b, rfl⟩ : ∃ b, x = [b] := by
      cases x with
      | nil => contradiction
      | cons b xs => cases xs <;> simp_all
    have h : wellFormed [b] = false := by cases b <;> rfl
    simp only [h, Bool.false_eq_true, ite_false]
    exact singleton_reject r b

end Cslib.Complexity.USTCON.Machine.Blocks
