/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.IntervalCylinderWidths
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Set Filter Function Metric TopologicalSpace Topology CompactCylinders unitInterval

namespace CylinderBoundsTest

-- Uniform over the starting compact set, not merely convergence for each fixed seed.
example {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (F : NonemptyCompacts C(X, X))
    (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ A, step F A = A ∧ TendstoUniformly (fun k (S : NonemptyCompacts X) ↦ (step F)^[k] S)
      (fun _ ↦ A) atTop := by
  obtain ⟨A,_,_,_,ha,_,hb⟩ := attraction F h
  refine ⟨A,ha,Metric.tendstoUniformly_iff.mpr fun ε he ↦ ?_⟩
  filter_upwards [(shrinking F h).eventually (gt_mem_nhds he)] with n hn S
  rw [dist_comm]; exact (hb S n).trans_lt hn

-- The perturbed maps need not be strict, and no pairing or common indexing of letters is given.
example {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (F : NonemptyCompacts C(X, X)) (G : ℕ → NonemptyCompacts C(X, X))
    (A : NonemptyCompacts X) (B : ℕ → NonemptyCompacts X) (ha : step F A = A)
    (hb : ∀ m, step (G m) (B m) = B m) (hg : Tendsto G atTop (𝓝 F))
    (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) : Tendsto B atTop (𝓝 A) := by
  apply Metric.tendsto_atTop.mpr; intro ε he
  obtain ⟨k,hk⟩ := ((shrinking F h).eventually (gt_mem_nhds (half_pos he))).exists
  have hz : Tendsto (fun m ↦ (k : ℝ) * dist (G m) F) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hg).const_mul (k : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds (half_pos he)))
  have ne (f) (hf : f ∈ F) (x y : X) : dist (f x) (f y) ≤ dist x y := by
    rcases eq_or_ne x y with rfl | hxy; · simp
    exact (h f hf x y hxy).le
  refine ⟨N,fun m hm ↦ ?_⟩; have hh := (perturbation F (G m) ne k).2 A (B m) ha (hb m)
  rw [dist_comm A, dist_comm F] at hh; exact hh.trans_lt (by linarith [hN m hm])

-- For the explicit pair even multiplying by an arbitrary constant cannot restore geometric decay.
example : ∃ F : NonemptyCompacts C(I, I), step F ⊤ = ⊤ ∧
    ¬ ∃ (C q : ℝ), 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, width F k ≤ C * q^k := by
  obtain ⟨_,_,F,_,_,_,full,rate⟩ := reciprocal_pair
  refine ⟨F,full,?_⟩; rintro ⟨C,q,h₀,hq,h⟩
  have lim : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) * q^k + q^k)) atTop (𝓝 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one h₀ hq).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ hq)).const_mul C
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  have he := h k; rw [rate, div_le_iff₀ (by positivity)] at he; nlinarith

-- In outer-first order the first constant letter wins, regardless of all later letters.
example (x : Bool) : word (fun n : ℕ ↦ fun _ : Bool ↦ decide (n = 0)) 2 x = true := rfl

end CylinderBoundsTest
