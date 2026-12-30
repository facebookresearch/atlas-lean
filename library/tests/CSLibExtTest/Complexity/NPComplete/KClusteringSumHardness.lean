/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KClusteringSumHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Algebra.BigOperators.Fin

/-! # Boundary cases for K-CLUSTERING SUM -/

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open Clustering (ClusteringInstance distance)
open BitstringEncoding Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The edge scan handles repeats, but does not itself symmetrize the input.
open Cslib.Complexity.Karp in
example : let s := encodeE 2 [(1, 0), (1, 0)]
    present s 1 0 = true ∧ present s 0 1 = false ∧ weight s 0 1 = 2 ∧ weight s 0 0 = 0 := by
  decide

-- With one part, both orders of the unique pair of points contribute to the sum.
private abbrev two (b : ℕ) : ClusteringInstance := ([[0, 1], [1, 0]], 1, b)

example (b : ℕ) : kClusteringSumDec (bitEncode (two b)) = true ↔ 2 ≤ b := by
  simp only [kClusteringSumDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, c, -, h⟩
    simpa [two, Fin.sum_univ_one, Fin.sum_univ_two, distance, Subsingleton.elim (c _) 0] using h
  · intro h
    have hw : WellFormed (two b) := by
      have hpos : 0 < b := by omega
      simp only [WellFormed, Clustering.WellFormed, distance, hpos, and_true]
      decide
    refine ⟨hw, fun _ => 0, fun j => ⟨0, Subsingleton.elim _ j⟩, ?_⟩
    simpa [two, Fin.sum_univ_one, Fin.sum_univ_two, distance] using h

-- Zero distance off the diagonal violates the metric restriction, regardless of the budget.
example : kClusteringSumDec (bitEncode (([[0, 0], [0, 0]], 1, 4) : ClusteringInstance)) = false := by
  have hn : ¬ WellFormed ([[0, 0], [0, 0]], 1, 4) := by
    intro h
    exact Nat.zero_ne_one ((h.2.1 0 (by decide) 1 (by decide)).mp rfl)
  simp [kClusteringSumDec, bitDecode_bitEncode, hn]

-- The witness must also reject undecodable SAT inputs.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, decodeCNF x = none → kClusteringSumDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kClusteringSum
  exact ⟨f, hf, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
