/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DefectiveSortingNetworkMemNP

/-!
# Tests for DEFECTIVE SORTING NETWORK membership

An empty program fails for every wire count of at least two, even if the wire count has a short
noncanonical encoding. A single comparator suffices at width two.
-/

namespace CSLibExtTest.Complexity.NPComplete.DefectiveSortingNetworkMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DefectiveSortingNetwork
open Cslib.Algorithms.Lean.SortingNetworks

private theorem empty_program {x : List Bool} {n : ℕ} (hn : 2 ≤ n)
    (hx : bitDecode (α := DefectiveSortingNetworkInstance) x = some (n, [])) :
    defectiveSortingNetworkDec x = true := by
  simp only [defectiveSortingNetworkDec, hx, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun h => ?_⟩
  let v : Fin n → ℤ := fun k => if k.val = 0 then 1 else 0
  have := h v (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn⟩ from Nat.zero_le _)
  simp [network, run, v] at this

private def sortedPair : List Bool :=
  bitEncode ((2, [(0, 1)]) : DefectiveSortingNetworkInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n : ℕ, 2 ≤ n → ∃ w : List Bool,
      let x := bitEncode ((n, []) : DefectiveSortingNetworkInstance)
      w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (delimit [false]).length ∧
      R (delimit [false], w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval sortedPair.length → R (sortedPair, w) = false) := by
  obtain ⟨p, R, hp, h⟩ := defectiveSortingNetwork_mem_NP
  refine ⟨p, R, hp, fun n hn => (h _).mp (empty_program hn (bitDecode_bitEncode _)),
    (h _).mp (empty_program (n := 2) le_rfl rfl), fun w hw => ?_⟩
  rw [Bool.eq_false_iff]
  intro hr
  have ha := (h _).mpr ⟨w, hw, hr⟩
  simp only [sortedPair, defectiveSortingNetworkDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
  exact ha.2 (sorts_of_sortsBool (by decide) ℤ)

end CSLibExtTest.Complexity.NPComplete.DefectiveSortingNetworkMemNP
