/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.MinCostFlowCertificate

/-! # Least-walk prices with no active residual arcs -/

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MinCostFlow Matrix

-- Fixed zero bounds exclude both copies even of negative loops. Arbitrary prices would
-- certify the flow, but the least-walk prices must be zero at every vertex.
example {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (c : E → ℝ) :
    ∃ π, IsResidualPotential tail head 0 0 0 c π ∧ π = 0 ∧
      ∀ g, 0 ≤ g ∧ g ≤ 0 ∧ (incidenceMatrix tail head) *ᵥ g = 0 → c ⬝ᵥ 0 ≤ c ⬝ᵥ g := by
  have inactive (a : ResidualArc (0 : E → ℝ) 0 0) : False := by
    rcases a with ⟨e | e, h⟩ <;> simp at h
  obtain ⟨cert, prices⟩ := residualPotential_certificate tail head 0 c
    (l := 0) (u := 0) (f := 0) ⟨le_rfl, le_rfl, by simp⟩
  obtain ⟨π, hπ, hleast⟩ := prices (by
    rintro v (_ | ⟨a, p⟩) h
    · exact (h.1 rfl).elim
    · exact (inactive a).elim)
  refine ⟨π, hπ, ?_, by simpa using cert π hπ⟩
  funext v
  obtain ⟨s, p, _, h⟩ := (hleast v).1
  cases p with
  | nil => simpa using h.symm
  | cons a p => exact (inactive a).elim
