/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OptimisticOptimization.PiyavskiiShubert
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum

/-!
# Tests for Piyavskii's algorithm

The examples bound the identity function on $[0, 1]$ by its envelope at the two ends, take a run
on the cone $-|y - 1/3|$ that evaluates $1/3$ third with certified gap $0$ after $3$ evaluations,
and take a run on the constant function $0$ with constant $1$, whose certified gap is $1/512$ after
$512$ evaluations and $1/1024 < 10^{-3}$ after $513$. The examples have no hypothesis.
-/

open Set

namespace Cslib.MachineLearning.OptimisticOptimization.PiyavskiiShubert

/-- The identity function, with Lipschitz constant $1$, lies below its envelope at the two ends
$0$ and $1$ on $[0, 1]$. -/
example : ∀ y ∈ Icc (0 : ℝ) 1,
    y ≤ envelope 1 (fun z => z) (fun k => if k = 0 then 0 else 1) 2 y := by
  refine (le_envelope_and_certifiedGap 1 (fun z => z) (LipschitzWith.id.lipschitzOnWith)
    (fun k => if k = 0 then 0 else 1) 2 (by norm_num) fun k hk => ?_).1
  by_cases h : k = 0 <;> simp [h]

/-- On the cone $-|y - 1/3|$ with constant $1$, a run of Piyavskii's algorithm evaluates $1/3$
third, and its certified gap after $3$ evaluations is $0$. -/
example : ∃ x : ℕ → ℝ, IsPiyavskiiRun 1 (fun y => 0 - 1 * |y - 1 / 3|) x ∧ x 2 = 1 / 3 ∧
    certifiedGap 1 (fun y => 0 - 1 * |y - 1 / 3|) x 3 = 0 := by
  obtain ⟨x, hx⟩ := exists_isPiyavskiiRun 1 (fun y => 0 - 1 * |y - 1 / 3|)
  exact ⟨x, hx, isPiyavskiiRun_cone 1 0 (1 / 3) one_pos ⟨by norm_num, by norm_num⟩ x hx⟩

/-- On the constant function $0$ with constant $1$, a run of Piyavskii's algorithm has certified
gap $1/512$ after $512$ evaluations, and $1/1024$, below $10^{-3}$, after $513$. -/
example : ∃ x : ℕ → ℝ, IsPiyavskiiRun 1 (fun _ => 0) x ∧
    certifiedGap 1 (fun _ => 0) x 512 = 1 / 512 ∧ certifiedGap 1 (fun _ => 0) x 513 = 1 / 1024 ∧
    (1 / 1024 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 / 512 := by
  obtain ⟨x, hx⟩ := exists_isPiyavskiiRun 1 (fun _ => 0)
  have h8 : Nat.log 2 (512 - 1) = 8 :=
    (Nat.log_eq_iff (Or.inl (by norm_num))).2 ⟨by norm_num, by norm_num⟩
  have h9 : Nat.log 2 (513 - 1) = 9 :=
    (Nat.log_eq_iff (Or.inl (by norm_num))).2 ⟨by norm_num, by norm_num⟩
  refine ⟨x, hx, ?_, ?_, by norm_num, by norm_num⟩
  · rw [certifiedGap_const 1 0 one_pos x hx 512 (by norm_num), h8]
    norm_num
  · rw [certifiedGap_const 1 0 one_pos x hx 513 (by norm_num), h9]
    norm_num

end Cslib.MachineLearning.OptimisticOptimization.PiyavskiiShubert
