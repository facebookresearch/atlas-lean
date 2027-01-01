/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DisjointUnitSums.Completion

/-! # Distinguishing corrections and constructing exact sums -/

open MathlibExt.NumberTheory.EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open MathlibExt.NumberTheory.DisjointUnitSums

variable {k N X Y T : ℕ} {σ : ℝ} (L : Labels T k)

example {i j : Fin k} {n : ℕ} {U V : Finset ℕ}
    (hu : Repairs L.R σ T Y (L.B i) U) (hv : Repairs L.R σ T Y (L.B j) V)
    (h : n ∈ U) (h' : n ∈ V) : i = j :=
  L.inj ((L.repair_marks hu h).symm.trans (L.repair_marks hv h'))

example {i j : Fin k} {n : ℕ} (hi : Final T (L.τ i) n) (hj : Final T (L.τ j) n) :
    i = j :=
  (L.final_dvd hj).mp ((L.final_dvd hi).mpr rfl)

example (hb : Budget N X Y T σ) (hw : (k : ℝ) ≤ weight (stock L.R X Y N)) :
    ∃ A : Fin k → Finset ℕ, (∀ i, (A i).Nonempty ∧ A i ⊆ Finset.Icc 1 N ∧ mass (A i) = 1) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  obtain ⟨A, ha, hm, hd⟩ := hb.construct L hw
  refine ⟨A, fun i => ⟨?_, ha i, hm i⟩, hd⟩
  by_contra! h
  simpa [h] using hm i
