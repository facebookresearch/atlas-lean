/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CriticalSitePercolation

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open MathlibExt.Probability.CriticalSitePercolationExplorationWanted
open scoped ENNReal

-- The two end faces of the diagonal meet at both ends of the same edge.
example : FaceAdjacent (0, 1) (1, 0) := by
  refine ⟨by decide, origin, step origin 0, ⟨0, rfl⟩, ?_, ?_⟩ <;> decide

-- A boundary contact with two interior faces is not a permissible endpoint.
example : AdmissibleMark {(0, 0)} origin := by unfold AdmissibleMark; decide
example : ¬ AdmissibleMark {(0, 0), (0, 1)} origin := by unfold AdmissibleMark; decide

-- Single-site crossings need no adjacency step, even if the two arcs are disjoint.
example {δ : ℝ} {n : ℕ} {c : Fin (n + 3) → HoneycombVertex} {F : Finset Site}
    {i j k : ℕ} {s : Site} (hs : s ∈ F) (ha : TouchesArc δ n c 0 i s)
    (hb : TouchesArc δ n c j k s) (ω : Site → Bool) :
    Crossing δ F n c 0 i j k (ω s) ω := by
  exact ⟨[s], by simp, by simp, by simp [hs], ⟨s, rfl, ha⟩, ⟨s, rfl, hb⟩⟩

example : criticalLaw {ω | ω (0, 0) = false} = (1 / 2 : ℝ≥0∞) :=
  criticalSitePercolation_exploration.2.1 _ _
