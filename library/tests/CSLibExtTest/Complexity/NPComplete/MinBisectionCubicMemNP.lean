/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinBisectionCubicMemNP

/-!
# Tests for the cubic MINIMUM BISECTION verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionCubicMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete MinBisectionCubic
open MinBisection (MinBisectionInstance)

private def complete (k : ℕ) : MinBisectionInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], k)

-- Probe both inputs and both witness fields: only the second query changes the threshold.
private def probe := verify (fun p => p == (bitEncode (complete 4), [true]))
  (fun p => p == (bitEncode (complete 1), [false]))

example : probe (bitEncode (complete 4), delimit [true] ++ [false]) = true := by decide +kernel
example : probe (bitEncode (complete 4), delimit [true] ++ [true]) = false := by decide +kernel
example : probe (bitEncode (complete 3), delimit [true] ++ [false]) = false := by decide
example : probe ([], []) = false := by decide

-- Cubicity is vacuous on zero vertices, but the bisection check still has to pass.
example : verify (fun p => (bitDecode (α := MinBisectionInstance) p.1).isSome) (fun _ => false)
    (bitEncode ((0, [], 0) : MinBisectionInstance), delimit []) = true := by decide
example : verify (fun p => (bitDecode (α := MinBisectionInstance) p.1).isSome) (fun _ => false)
    ([true], delimit []) = false := by decide

-- A genuine bisection of K₄ has four crossing edges: take {0, 1} as one side.
private theorem complete_yes : minBisectionCubicDec (bitEncode (complete 4)) = true := by
  classical
  simp only [minBisectionCubicDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold MinBisection.WellFormed complete; decide, ?_⟩,
    {0, 1}, by decide, by decide, ?_⟩
  · have hg : Graph (complete 4) = ⊤ := by
      ext u v
      exact (by decide : ∀ a b : Fin 4, a ≠ b ∧
        ((a.val, b.val) ∈ (complete 4).2.1 ∨ (b.val, a.val) ∈ (complete 4).2.1) ↔ a ≠ b) u v
    rw [hg]
    have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
    simp only [Fintype.card_fin] at h
    convert h using 1 <;> rfl
  · rintro ⟨cut, hs, hl, hc⟩
    let S : Finset ℕ := {0, 1}
    let crosses := fun e : ℕ × ℕ => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
    have he : cut.filter crosses = cut := List.filter_eq_self.mpr fun e h => decide_eq_true (hc e h)
    have h := (hs.filter crosses).length_le
    rw [he, hl] at h
    exact (by decide : ¬ 5 ≤ ((complete 4).2.1.filter crosses).length) h

-- The same bounded verifier rejects a noncubic graph and an undecodable string.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (complete 4)).length ∧
      V (bitEncode (complete 4), w) = true) ∧
    ∀ x ∈ [[true], bitEncode ((2, [], 0) : MinBisectionInstance)],
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hv, h⟩ := minBisectionCubic_mem_NP
  refine ⟨p, V, hv, (h _).mp complete_yes, ?_⟩
  intro x hx w hw
  apply Bool.eq_false_iff.mpr
  intro ha
  have hy := (h x).mpr ⟨w, hw, ha⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have hd : bitDecode (α := MinBisectionInstance) [true] = none := rfl
    simp [minBisectionCubicDec, hd] at hy
  · classical
    simp only [minBisectionCubicDec, bitDecode_bitEncode, decide_eq_true_eq] at hy
    have hd := (Graph (2, [], 0)).degree_lt_card_verts (0 : Fin 2)
    rw [hy.1.2 0, Fintype.card_fin] at hd
    exact (by decide : ¬ 3 < 2) hd

end CSLibExtTest.Complexity.NPComplete.MinBisectionCubicMemNP
