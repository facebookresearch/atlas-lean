/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceExistsConvexCentroidFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-! # Two- and three-point centroids on the real line -/

namespace DomainsTest.Biology.ComputationalBiology.PhylogeneticTreeSpaceExistsConvexCentroidFn

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open MathlibExt.Geometry.CATZeroSpaceShared Filter Topology

private lemma real_isCATZero : IsCATZero ℝ := by
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro x y
    by_cases h : x ≤ y
    · refine ⟨fun t => x + t, add_zero _, ?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · intro s _ t _
        rw [Real.dist_eq, show x + s - (x + t) = s - t by ring]
    · refine ⟨fun t => x - t, sub_zero _, ?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        ring
      · intro s _ t _
        rw [Real.dist_eq, show x - s - (x - t) = -(s - t) by ring, abs_neg]
  · intro x y z w
    simp only [Real.dist_eq, sq_abs]
    nlinarith only [sq_nonneg (x - y + z - w)]

private lemma centroid_pair_eq_average {c : (Fin 2 → ℝ) → ℝ}
    (hc : IsCentroidFn 0 c) (Y : Fin 2 → ℝ) : c Y = (Y 0 + Y 1) / 2 := by
  have hm : IsMidpoint (Y 0) (Y 1) (c Y) := hc Y
  have h₀ := hm.1
  have h₁ := hm.2
  simp only [Real.dist_eq] at h₀ h₁
  rcases abs_eq_abs.mp (h₀.trans h₁.symm) with h | h
  · linarith
  · have he : Y 0 = Y 1 := by linarith
    have hzero : dist (Y 0) (c Y) = 0 := by simpa [he] using hm.1
    have hcY := dist_eq_zero.mp hzero
    linarith

private lemma centroid_triple_eq_average {c : (Fin 3 → ℝ) → ℝ} (hc : IsCentroidFn 1 c)
    (Y : Fin 3 → ℝ) : c Y = (Y 0 + Y 1 + Y 2) / 3 := by
  obtain ⟨c', hc', hlim⟩ := hc
  have hstep (Z : Fin 3 → ℝ) : ∑ i, centroidStep c' Z i = ∑ i, Z i := by
    rw [Fin.sum_univ_three (centroidStep c' Z), Fin.sum_univ_three Z]
    simp only [centroidStep, centroid_pair_eq_average hc']
    change (Z 1 + Z 2) / 2 + (Z 0 + Z 2) / 2 + (Z 0 + Z 1) / 2 = Z 0 + Z 1 + Z 2
    ring
  have hsum (k : ℕ) : ∑ i, (centroidStep c')^[k] Y i = ∑ i, Y i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
  have ht := ((hlim Y 0).add (hlim Y 1)).add (hlim Y 2)
  have ht' : Tendsto (fun _ : ℕ => ∑ i, Y i) atTop (𝓝 (∑ i, Y i)) := tendsto_const_nhds
  have he := tendsto_nhds_unique_of_forall ht ht' (fun k => by
    rw [← Fin.sum_univ_three ((centroidStep c')^[k] Y)]
    exact hsum k)
  rw [Fin.sum_univ_three] at he
  linarith

-- Moving just the second endpoint by two moves the midpoint by one.
example : ∃ c : (Fin 2 → ℝ) → ℝ, c ![0, 4] = 2 ∧ c ![0, 6] = 3 ∧
    dist (c ![0, 4]) (c ![0, 6]) ≤ 1 := by
  obtain ⟨c, hc, hdist⟩ := exists_convex_centroidFn real_isCATZero 0
  refine ⟨c, ?_, ?_, ?_⟩
  · norm_num [centroid_pair_eq_average hc]
  · norm_num [centroid_pair_eq_average hc]
  · simpa [Fin.sum_univ_two, Real.dist_eq, show |(4 : ℝ) - 6| = 2 by norm_num] using
      hdist ![0, 4] ![0, 6]

-- Every coordinate of the iterates converges to four for the family (0, 3, 9).
-- Moving nine to twelve raises the centroid by one.
example : ∃ (c : (Fin 3 → ℝ) → ℝ) (c' : (Fin 2 → ℝ) → ℝ),
    IsCentroidFn 0 c' ∧ c ![0, 3, 9] = 4 ∧ c ![0, 3, 12] = 5 ∧
      (∀ i, Tendsto (fun k => (centroidStep c')^[k] ![0, 3, 9] i) atTop (𝓝 4)) ∧
      dist (c ![0, 3, 9]) (c ![0, 3, 12]) ≤ 1 := by
  obtain ⟨c, hc, hdist⟩ := exists_convex_centroidFn real_isCATZero 1
  have h₀ : c ![0, 3, 9] = 4 := by norm_num [centroid_triple_eq_average hc]
  have h₁ : c ![0, 3, 12] = 5 := by norm_num [centroid_triple_eq_average hc]
  obtain ⟨c', hc', hlim⟩ := hc
  refine ⟨c, c', hc', h₀, h₁, fun i => ?_, ?_⟩
  · simpa only [h₀] using hlim ![0, 3, 9] i
  · let Y : Fin 3 → ℝ := ![0, 3, 9]
    let Z : Fin 3 → ℝ := ![0, 3, 12]
    have hsum : ∑ i, dist (Y i) (Z i) = 3 := by
      rw [Fin.sum_univ_three (fun i => dist (Y i) (Z i))]
      norm_num [Y, Z, Real.dist_eq]
    have h := hdist Y Z
    rw [hsum] at h
    norm_num at h
    exact h

end DomainsTest.Biology.ComputationalBiology.PhylogeneticTreeSpaceExistsConvexCentroidFn
