/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.SquarePartitionOfUnity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for smooth square partitions of unity

A smooth angle gives a pair of cutoffs on the unit circle. The last example
separates smoothness of a cutoff from smoothness of its square.
-/

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open EuclideanSpace (IsSquarePartitionOfUnity)
open scoped ContDiff

example {n : ℕ} {u : Rn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSquarePartitionOfUnity (fun (j : Bool) x =>
      if j then Real.sin (u x) else Real.cos (u x)) := by
  constructor
  · intro j
    cases j
    · exact hu.cos
    · exact hu.sin
  · intro x
    rw [Fintype.sum_bool]
    exact Real.sin_sq_add_cos_sq (u x)

-- The signs of the cutoffs are independent of the normalization.
example (n : ℕ) :
    IsSquarePartitionOfUnity (fun (j : Bool) (_ : Rn n) => if j then -3 / 5 else 4 / 5) := by
  constructor
  · intro j
    exact contDiff_const
  · intro x
    rw [Fintype.sum_bool]
    norm_num

-- Two halves give an ordinary partition whose squares sum to only one half.
example (n : ℕ) :
    ¬ IsSquarePartitionOfUnity (fun (_ : Bool) (_ : Rn n) => 1 / 2) := by
  intro h
  have h0 := h.2 0
  rw [Fintype.sum_bool] at h0
  norm_num at h0

-- Even in dimension zero the origin needs a nonempty family.
example : ¬ IsSquarePartitionOfUnity (fun (_ : Fin 0) (_ : Rn 0) => 0) := by
  intro h
  have h0 := h.2 0
  simp at h0

-- A sign jump preserves the square but violates the intermediate value property.
open scoped Classical in
example {n : ℕ} (x : Rn n) (hx : x ≠ 0) :
    let σ : Rn n → ℝ := fun y => if y = 0 then -1 else 1
    (∀ y, σ y ^ 2 = 1) ∧ ¬ IsSquarePartitionOfUnity (fun _ : Unit => σ) := by
  intro σ
  have hs : ∀ y, σ y ^ 2 = 1 := by
    intro y
    by_cases hy : y = 0 <;> norm_num [σ, hy]
  refine ⟨hs, ?_⟩
  intro h
  have hc : Continuous σ := (h.1 ()).continuous
  have hp : IsPreconnected (Set.univ : Set (Rn n)) := convex_univ.isPreconnected
  have hz : (0 : ℝ) ∈ Set.Icc (σ 0) (σ x) := by
    change σ 0 ≤ 0 ∧ 0 ≤ σ x
    norm_num [σ, hx]
  obtain ⟨y, _, hy⟩ :=
    hp.intermediate_value (Set.mem_univ 0) (Set.mem_univ x) hc.continuousOn hz
  have hsq := hs y
  norm_num [hy] at hsq
