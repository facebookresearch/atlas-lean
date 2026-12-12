/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.InfiniteOscillation
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An actual oscillating sequence and the boundary case of constant sequences -/

open Filter Topology

namespace InfiniteOscillationTest

private def zig (n : ℕ) : ℝ := if Even n then -((n / 2 : ℕ) : ℝ) else ((n / 2 : ℕ) : ℝ)

private lemma low (k : ℕ) : zig (2 * k) = -(k : ℝ) := by simp [zig]
private lemma high (k : ℕ) : zig (2 * k + 1) = (k : ℝ) := by
  simp [zig, show (2 * k + 1) / 2 = k by omega]

-- In the explicit sequence 0,0,-1,1,-2,2,... the identity map already interleaves both escapes.
private lemma extrema : liminf (fun n ↦ (zig n : EReal)) atTop = ⊥ ∧
    limsup (fun n ↦ (zig n : EReal)) atTop = ⊤ := by
  apply (Real.opposite_infinite_extrema_iff_interleaved_subsequence zig).mpr
  refine ⟨id, strictMono_id, ?_, ?_⟩
  · simpa only [id_eq, low, Function.comp_def] using
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · simpa only [id_eq, high] using (tendsto_natCast_atTop_atTop (R := ℝ))

example : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun k ↦ zig (i (2 * k))) atTop atBot ∧
    Tendsto (fun k ↦ zig (i (2 * k + 1))) atTop atTop :=
  (Real.opposite_infinite_extrema_iff_interleaved_subsequence zig).mp extrema

-- Different growth rates force genuine selection rather than reusing every term.
example : ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ k,
    zig (i (2 * k)) < -(k : ℝ) - 10 ∧ (k : ℝ) ^ 2 + 7 < zig (i (2 * k + 1)) :=
  Real.exists_interleaved_excursions_of_infinite_extrema zig extrema.1 extrema.2
    (fun k ↦ -(k : ℝ) - 10) (fun k ↦ (k : ℝ) ^ 2 + 7)

example : ¬ ∃ a : EReal, Tendsto (fun n ↦ (zig n : EReal)) atTop (𝓝 a) :=
  Real.not_convergent_of_opposite_infinite_extrema zig extrema.1 extrema.2

-- An ordinary constant sequence does have an extended limit, so it cannot meet both hypotheses.
example : ¬ (liminf (fun _ : ℕ ↦ ((0 : ℝ) : EReal)) atTop = ⊥ ∧
    limsup (fun _ : ℕ ↦ ((0 : ℝ) : EReal)) atTop = ⊤) := by
  rintro ⟨hlo, hhi⟩
  exact Real.not_convergent_of_opposite_infinite_extrema (fun _ ↦ 0) hlo hhi
    ⟨((0 : ℝ) : EReal), tendsto_const_nhds⟩

end InfiniteOscillationTest
