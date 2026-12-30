/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.TwoSexViability
import Mathlib.Tactic.NormNum

/-! Tests for the order of the sexes, the neutral case and both strict stability thresholds. -/

open MathlibExt.Biology.PopulationGenetics.Classical.TwoSexViability
open Filter Topology

namespace DomainsTest.Biology.PopulationGenetics.Classical.TwoSexViability

example : step ![3, 1] ![1, 3] ![1, 1] !₂[1, 1 / 2] = !₂[7 / 8, 5 / 8] := by
  ext i
  fin_cases i <;> norm_num [step]

-- If the two pools are fixed for opposite alleles, every offspring is heterozygous.
example : step ![1, 1] ![1, 1] ![1, 1] !₂[0, 1] = !₂[1 / 2, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [step]

-- With equal viabilities the whole diagonal is fixed, including interior points.
example (t : ℝ) : step (fun _ => 1) (fun _ => 1) (fun _ => 1) !₂[t, t] = !₂[t, t] := by
  ext i
  fin_cases i <;> simp [step] <;> ring_nf

example :
    let T := step (fun _ => 1) (fun _ => 2) (fun _ => 4)
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ square, dist x 0 < δ →
      (∀ n : ℕ, dist (T^[n] x) 0 < ε) ∧ Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 0)) ∧
    (∃ ε > 0, ∀ δ > 0, ∃ x ∈ square, dist x !₂[1, 1] < δ ∧
      ∃ n : ℕ, ε < dist (T^[n] x) !₂[1, 1]) := by
  obtain ⟨_, _, h₀, h₁⟩ := monomorphic_stability (fun _ => 1) (fun _ => 2) (fun _ => 4)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h₀.2.2.2.2.1 (by norm_num), h₁.2.2.2.2.2 (by norm_num)⟩

end DomainsTest.Biology.PopulationGenetics.Classical.TwoSexViability
