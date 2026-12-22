/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OddCycleTransversalMemNP
import Mathlib.Tactic.FinCases

/-!
# ODD CYCLE TRANSVERSAL NP membership tests

The tests decide the triangle with budgets one and zero and a two-vertex instance that lists its
edge in both orientations, which is malformed although its graph is bipartite. They extract the
verifier that NP membership provides: some short certificate passes on the triangle with budget
one, and no short certificate passes on the other two instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.OddCycleTransversalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

-- The triangle on `{0, 1, 2}` with budget `K`.
private abbrev triangle (K : ℕ) : OddCycleTransversalInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], K)

-- The edge `{0, 1}` listed in both orientations, with budget `0`.
private abbrev doubled : OddCycleTransversalInstance := (2, [(0, 1), (1, 0)], 0)

private theorem triangle_adj (K : ℕ) (a b : Fin 3) : (Graph (triangle K)).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- Removing vertex `0` leaves the single edge `{1, 2}`.
private theorem triangle_one_accepted :
    oddCycleTransversalDec (bitEncode (triangle 1)) = true := by
  classical
  simp only [oddCycleTransversalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0}, by decide,
    ⟨SimpleGraph.Coloring.mk (fun v => if (v.1 : ℕ) = 1 then 0 else 1) ?_⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, triangle_adj] at huv
  have hu' : u ≠ 0 := by simpa using hu
  have hv' : v ≠ 0 := by simpa using hv
  fin_cases u <;> fin_cases v <;> simp_all

-- With nothing removed, two colors cannot separate three pairwise adjacent vertices.
private theorem triangle_zero_rejected :
    oddCycleTransversalDec (bitEncode (triangle 0)) = false := by
  classical
  simp only [oddCycleTransversalDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨S, hS, ⟨c⟩⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  subst hS0
  have mem : ∀ x : Fin 3, x ∈ (↑(∅ : Finset (Fin 3))ᶜ : Set (Fin 3)) := fun x => by simp
  have h01 := c.valid (v := ⟨0, mem 0⟩) (w := ⟨1, mem 1⟩) (by simp [triangle_adj])
  have h12 := c.valid (v := ⟨1, mem 1⟩) (w := ⟨2, mem 2⟩) (by simp [triangle_adj])
  have h02 := c.valid (v := ⟨0, mem 0⟩) (w := ⟨2, mem 2⟩) (by simp [triangle_adj])
  have := (c ⟨0, mem 0⟩).isLt
  have := (c ⟨1, mem 1⟩).isLt
  have := (c ⟨2, mem 2⟩).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h02
  omega

private theorem doubled_rejected : oddCycleTransversalDec (bitEncode doubled) = false := by
  have hw : ¬ WellFormed doubled := by unfold WellFormed; decide
  simp [oddCycleTransversalDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 1)).length ∧
      R (bitEncode (triangle 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 0)).length →
      R (bitEncode (triangle 0), w) = false) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode doubled).length →
      R (bitEncode doubled, w) = false := by
  obtain ⟨p, R, hR, h⟩ := oddCycleTransversal_mem_NP
  refine ⟨p, R, hR, (h _).mp triangle_one_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode (triangle 0), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [triangle_zero_rejected] at ha
      contradiction
  · cases hr : R (bitEncode doubled, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [doubled_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.OddCycleTransversalMemNP
