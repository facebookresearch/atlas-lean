/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.ContinuousMap.PeriodicAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

open Function Set Filter Topology Metric Real

example {F : ℕ → ℝ → ℝ} (hP : ∀ n, Periodic (F n) (2 * π))
    (h : TendstoUniformly F sin atTop) : TendstoUniformlyOn F sin atTop (Ico 0 (2 * π)) :=
  (tendstoUniformly_periodic_iff_on_Ico (by positivity) hP sin_periodic).mp h

-- The right endpoint is excluded; global convergence nevertheless follows, including there.
example {F : ℕ → ℝ → ℝ} (hP : ∀ n, Periodic (F n) (2 * π))
    (h : TendstoUniformlyOn F sin atTop (Ico 0 (2 * π))) : TendstoUniformly F sin atTop :=
  (tendstoUniformly_periodic_iff_on_Ico (by positivity) hP sin_periodic).mpr h

private theorem constant_family (a : ℕ → ℝ) : UniformEquicontinuous (fun n (_ : ℝ) => a n) :=
  Metric.uniformEquicontinuous_iff.mpr fun ε hε =>
    ⟨1, zero_lt_one, fun _ _ _ n => by simpa using hε⟩

-- A singleton compact range and an arbitrary positive period are allowed.
example : ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Continuous g ∧ Periodic g 1 ∧
    TendstoUniformly (fun (_ : ℕ) (_ : ℝ) => (7 : ℝ)) g atTop := by
  exact exists_uniform_subsequence_of_periodic_compact_range zero_lt_one
    (fun _ _ => 7) (fun _ _ => rfl) (constant_family _) (isCompact_singleton (x := (7 : ℝ)))
    (fun _ _ _ => mem_singleton _)

-- Boundedness and periodicity need not give convergence of the full sequence.
example : ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
    TendstoUniformly (fun n (_ : ℝ) => (-1 : ℝ) ^ (φ n)) g atTop := by
  exact exists_uniform_subsequence_of_two_pi_periodic (fun n _ => (-1)^n)
    (fun _ _ => rfl) (constant_family _) ⟨1, by simp⟩
