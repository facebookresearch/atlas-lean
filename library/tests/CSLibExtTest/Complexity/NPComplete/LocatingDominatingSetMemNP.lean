/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LocatingDominatingSetMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests for the LOCATING-DOMINATING SET verifier

Check the verifier supplied by NP membership on edgeless graphs, a star with twin leaves,
and an edge list containing both orientations of the same edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.LocatingDominatingSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

private abbrev star : LocatingDominatingSetInstance := (3, [(0, 1), (2, 0)], 1)

-- The center dominates both leaves, but does not distinguish them.
private theorem twins : locatingDominatingSetDec (bitEncode star) = false := by
  simp only [locatingDominatingSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hcard, dom, loc⟩
  change Finset (Fin 3) at S
  change S.card ≤ 1 at hcard
  have leaf (v : Fin 3) (hv : v ≠ 0) : v ∈ S ∨ (0 : Fin 3) ∈ S := by
    rcases dom v with h | ⟨u, hu, h⟩
    · exact Or.inl h
    · right
      have : u = (0 : Fin 3) := by
        fin_cases u <;> fin_cases v <;> simp_all [star, Graph, Cslib.Complexity.Karp.edgeGraph]
      exact this ▸ hu
  have h0 : (0 : Fin 3) ∈ S := by
    by_contra hn
    have h := Finset.card_le_one.mp hcard 1 ((leaf 1 (by decide)).resolve_right hn)
      2 ((leaf 2 (by decide)).resolve_right hn)
    exact absurd h (by decide)
  have center (z : Fin 3) (hz : z ∈ S) := Finset.card_le_one.mp hcard z hz 0 h0
  apply loc (1 : Fin 3) (2 : Fin 3) (fun h => absurd (center 1 h) (by decide))
    (fun h => absurd (center 2 h) (by decide)) (by decide)
  ext z
  by_cases hz : z ∈ S
  · obtain rfl := center z hz
    simp [star, Graph, Cslib.Complexity.Karp.edgeGraph]
  · simp [hz]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n : ℕ, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (n, ([] : List (ℕ × ℕ)), n)).length ∧
      V (bitEncode (n, ([] : List (ℕ × ℕ)), n), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode star).length → V (bitEncode star, w) = false) := by
  obtain ⟨p, V, hV, iffV⟩ := locatingDominatingSet_mem_NP
  refine ⟨p, V, hV, fun n => (iffV _).mp ?_, fun w hw => ?_⟩
  · simp only [locatingDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [WellFormed], Finset.univ, by simp, ?_, ?_⟩
    · exact fun a => Or.inl (Finset.mem_univ a)
    · exact fun u _ hu => (hu (Finset.mem_univ u)).elim
  · apply Bool.eq_false_iff.mpr
    intro hv
    exact Bool.false_ne_true (twins.symm.trans ((iffV _).mpr ⟨w, hw, hv⟩))

example : locatingDominatingSetDec
    (bitEncode ((2, [(1, 0), (0, 1)], 2) : LocatingDominatingSetInstance)) = false := by
  simp [locatingDominatingSetDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.LocatingDominatingSetMemNP
