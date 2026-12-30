/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusteringHardness

/-!
# Tests for CLUSTERING

Check nonempty blocks and the inclusive distance bound, and apply the reduction to the
empty conjunction and to malformed inputs.
-/

open MetaMathlibExt.Complexity.NPComplete.Clustering MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

example : clusteringDec (bitEncode (([[0, 1], [1, 0]], 1, 1) : ClusteringInstance)) = true := by
  simp only [clusteringDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ => 0, ?_, ?_⟩
  · simp [WellFormed, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one, distance]
  · change Function.Surjective (fun _ : Fin 2 => (0 : Fin 1))
    exact fun k => ⟨0, Subsingleton.elim _ k⟩
  · change ∀ i j : Fin 2, (0 : Fin 1) = 0 → distance ([[0, 1], [1, 0]], 1, 1) i j ≤ 1
    decide

example : ¬ ClusteringFeasible ([[0]], 2, 1) := by
  rintro ⟨c, hc, -⟩
  change Fin 1 → Fin 2 at c
  obtain ⟨i, hi⟩ := hc 0
  obtain ⟨j, hj⟩ := hc 1
  have h : i = j := Subsingleton.elim (α := Fin 1) _ _
  exact (by decide : (0 : Fin 2) ≠ 1) (hi.symm.trans ((congrArg c h).trans hj))

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    clusteringDec (f (encodeCNF [])) = true ∧
    ∀ x, decodeCNF x = none → clusteringDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_clustering
  refine ⟨f, hf, ?_, fun x hx => ?_⟩
  · have hy : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    rw [← h]
    simp [satDec, hy]
  · have hn : x ∉ SATLang := by
      rintro ⟨φ, rfl, -⟩
      rw [decodeCNF_encodeCNF] at hx
      contradiction
    rw [← h]
    simp [satDec, hn]
