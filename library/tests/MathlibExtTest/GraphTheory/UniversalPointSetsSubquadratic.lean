/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.UniversalPointSetsSubquadratic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

namespace MathlibExtTest.GraphTheory.UniversalPointSetsSubquadratic

open Filter MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted

-- A common point set below any prescribed positive fraction of the quadratic bound.
example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset (ℝ × ℝ),
      (P.card : ℝ) < ε * (n : ℝ) ^ 2 ∧ UPSS.IsUniversalPointSet P n := by
  obtain ⟨f, hf, sets⟩ := ExistsSubquadraticUniversalPointSet_holds
  filter_upwards [hf.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n h hn
  obtain ⟨P, hP, hU⟩ := sets n
  change (f n : ℝ) / (n : ℝ) ^ 2 < ε at h
  have hn' : 0 < (n : ℝ) ^ 2 := by positivity
  exact ⟨P, lt_of_le_of_lt (Nat.cast_le.mpr hP) ((div_lt_iff₀ hn').mp h), hU⟩

-- The same set accommodates two independently chosen planar graphs.
example {n : ℕ} (G H : SimpleGraph (Fin n)) (hG : G.IsPlanar) (hH : H.IsPlanar) :
    ∃ (P : Finset (ℝ × ℝ)) (p q : Fin n → ℝ × ℝ),
      UPSS.IsStraightLinePlanarEmbedding G p ∧ UPSS.IsStraightLinePlanarEmbedding H q ∧
      ∀ v, p v ∈ P ∧ q v ∈ P := by
  obtain ⟨_, _, sets⟩ := ExistsSubquadraticUniversalPointSet_holds
  obtain ⟨P, _, hP⟩ := sets n
  obtain ⟨p, hp, mp⟩ := hP G hG
  obtain ⟨q, hq, mq⟩ := hP H hH
  exact ⟨P, p, q, hp, hq, fun v ↦ ⟨mp v, mq v⟩⟩

end MathlibExtTest.GraphTheory.UniversalPointSetsSubquadratic
