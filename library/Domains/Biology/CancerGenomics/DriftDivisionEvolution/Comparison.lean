/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Poisson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Comparison of trajectories with the bounded approximants -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates

noncomputable section
local notation "E" => symmetricSpace

variable {G : DaughterDensity} {m σ α t T : ℝ} {x y : E}

/-- Derivative of a bounded approximant acting on a fixed initial state. -/
public theorem U_apply_derivative (h : Rates G m σ α) (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => h.U n s x) (h.U n t (h.Y n x)) t := by
  have hd := (h.U_derivative n t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero, mul_apply_eq_comp] at hd
  exact hd

private theorem backwards {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℝ → X →L[ℝ] X} {A : X →L[ℝ] X} {s : ℝ} {g : ℝ → X} {v : X}
    (hV : HasDerivAt V (V (t - s) * A) (t - s))
    (hg : HasDerivWithinAt g v (Icc 0 t) s) :
    HasDerivWithinAt (fun u => V (t - u) (g u)) (V (t - s) (v - A (g s))) (Icc 0 t) s := by
  have hd := (hV.comp_const_sub t s).hasDerivWithinAt.clm_apply hg
  rw [map_sub, sub_eq_add_neg, add_comm]
  rw [neg_apply, mul_apply_eq_comp] at hd
  exact hd

/-- For `t ≥ 0`, if the derivative of `g` within `[0,t]` differs from its bounded generator by
at most `C` throughout that interval, then the endpoint differs from the approximant with the
same initial state by at most `C t`. -/
public theorem compare_path (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t)
    {g g' : ℝ → E} (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt g (g' s) (Icc 0 t) s)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 t, ‖g' s - h.Y n (g s)‖ ≤ C) :
    ‖g t - h.U n t (g 0)‖ ≤ C * t := by
  let F (s : ℝ) := h.U n (t - s) (g s)
  let D (s : ℝ) := h.U n (t - s) (g' s - h.Y n (g s))
  have hf (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt F (D s) (Icc 0 t) s :=
    backwards (V := h.U n) (A := h.Y n) (h.U_derivative n (t - s)) (hd s hs)
  have hd' (s) (hs : s ∈ Icc 0 t) : ‖D s‖ ≤ C :=
    (h.U_contracts n (sub_nonneg.mpr hs.2) _).trans (hb s hs)
  have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hd' (convex_Icc 0 t)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa only [F, sub_self, h.U_zero, one_apply_eq_self, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg ht] using hc

/-- The difference between two approximants at a nonnegative time is bounded by that time
times the norm of the difference of their bounded generators on the initial state. -/
public theorem compare_U (h : Rates G m σ α) (i j : ℕ) (x : E) (ht : 0 ≤ t) :
    dist (h.U i t x) (h.U j t x) ≤ dist (h.Y i x) (h.Y j x) * t := by
  rw [dist_eq_norm, dist_eq_norm]
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖h.U i s (h.Y i x) - h.Y j (h.U i s x)‖ ≤ ‖h.Y i x - h.Y j x‖ := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (h.Y_commute_U j i s).eq,
      mul_apply_eq_comp, mul_apply_eq_comp, ← map_sub]
    exact h.U_contracts i hs.1 _
  have hc := h.compare_path j ht (g := fun s => h.U i s x) (g' := fun s => h.U i s (h.Y i x))
    (fun s _ => (h.U_apply_derivative i x s).hasDerivWithinAt) hb
  rw [h.U_zero, one_apply_eq_self] at hc
  exact hc

private theorem cauchy_on_pair (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m)
    (hT : 0 ≤ T) : UniformCauchySeqOn (fun n s => h.U n s x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  have hT' : 0 < T + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h.Y_tendsto hp).cauchySeq _ (div_pos he hT')
  refine ⟨N, fun i hi j hj s hs => ?_⟩
  refine (h.compare_U i j x hs.1).trans_lt ?_
  have ht := (lt_div_iff₀ hT').mp (hN i hi j hj)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hs.2.trans (by linarith : T ≤ T + 1))
    dist_nonneg) ht

/-- Every orbit of the approximants is uniformly Cauchy on each bounded nonnegative
time interval starting at zero. -/
public theorem U_cauchy (h : Rates G m σ α) (x : E) (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun n s => h.U n s x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨u, v, hp, hu⟩ := h.dense_pairs x he'
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (h.cauchy_on_pair hp hT) _ he'
  refine ⟨N, fun i hi j hj s hs => ?_⟩
  have hd (n) : dist (h.U n s x) (h.U n s u) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (h.U_contracts n hs.1 _).trans_lt (by rwa [dist_eq_norm] at hu)
  have hb := dist_triangle4_right (h.U i s x) (h.U j s x) (h.U i s u) (h.U j s u)
  exact hb.trans_lt (by linarith [hd i, hd j, hN i hi j hj s hs])

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates
