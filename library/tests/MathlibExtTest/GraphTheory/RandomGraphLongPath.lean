/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphLongPath
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-! # Tests for long paths in uniform random graphs -/

open Filter Finset MathlibExt.GraphTheory.RandomGraphLongPathErdosProblem900Wanted

-- The proportion is zero for an impossible edge count, even at a zero length threshold.
example {n m : ℕ} (h : n.choose 2 < m) : longPathProportion n m 0 = 0 := by
  classical
  have hden : univ.filter (fun G : SimpleGraph (Fin n) => #G.edgeFinset = m) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro G _ hG
    have hle := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin, hG] at hle
    exact h.not_ge hle
  simp [longPathProportion, hden]

-- With one edge per vertex on average, a fixed positive fraction is attainable.
example : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, 9 / 10 < longPathProportion n n (d * n) := by
  obtain ⟨f, hf, _, _, h⟩ := randomGraphLinearPath_holds
  refine ⟨f 1, hf 1 (by norm_num), ?_⟩
  simpa using (h 1 (by norm_num)).eventually_const_lt (by norm_num : (9 : ℝ) / 10 < 1)
