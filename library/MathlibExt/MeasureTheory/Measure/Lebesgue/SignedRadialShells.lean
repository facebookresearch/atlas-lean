/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Group.Indicator

/-! # Signed sums of radial shell indicators -/

open Metric

namespace MeasureTheory

/-- **Signed radial shell sums as differences of ball indicators.** In any Euclidean dimension
$d \in \mathbb{N}$, take $n \in \mathbb{N}$ closed intervals $[a_i,b_i]$ with
$0 < a_i < b_i$ and real weights $s_i \in \mathbb{R}$. For Lebesgue-almost every $x$, the
weighted sum of the indicators of $a_i \le \|x\|_2 \le b_i$ equals the sum with the same
weights of the outer closed ball indicators minus the inner closed ball indicators, all centered
at zero. The inner spheres are the exceptional boundaries. The source uses $d \ge 2$, $n \ge 1$,
pairwise disjoint shells, and signs $s_i \in \{-1, 1\}$; the termwise almost-everywhere
identity holds without those restrictions.

Source: I. Safran and O. Shamir, Depth-width tradeoffs in approximating natural functions with
neural networks, Proceedings of the 34th International Conference on Machine Learning (ICML 2017),
PMLR 70, 2979–2987, https://proceedings.mlr.press/v70/safran17a.html, Section 3, proof of
Theorem 1, signed-shell decomposition following equation (4) (not read; unverified). -/
public theorem signed_radial_shells_ae_eq_sum_sub_closedBall {d n : ℕ}
    (a b s : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      (∑ i, s i * (Set.Icc (a i) (b i)).indicator (fun _ => (1 : ℝ)) ‖x‖) =
        ∑ i, s i * ((closedBall 0 (b i)).indicator (fun _ => (1 : ℝ)) x -
          (closedBall 0 (a i)).indicator (fun _ => (1 : ℝ)) x) := by
  classical
  have outside (i : Fin n) : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ‖x‖ ≠ a i := by
    simpa [Metric.mem_sphere] using measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere_of_ne_zero volume (0 : EuclideanSpace ℝ (Fin d)) (ha i).ne')
  filter_upwards [ae_all_iff.mpr outside] with x hx
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.sub_apply, ← Set.indicator_sdiff (closedBall_subset_closedBall (hab i).le)]
  have h : a i < ‖x‖ ↔ a i ≤ ‖x‖ := ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (hx i).symm⟩
  simp only [Set.indicator_apply, Set.mem_Icc, Set.mem_sdiff, mem_closedBall, dist_zero_right,
    not_le, h, and_comm]

end MeasureTheory
