/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.FluxTopes

/-!
# Tests for flux tope signs

A free reversible reaction can run backward even at a maximal sign. A reaction forced to
zero by the steady-state equation gives a maximal sign with a zero coordinate instead.
-/

namespace DomainsTest.Biology.Dynamics.FluxTopes

open Domains.Biology.Dynamics.FluxTopes WantedExt.Biology.ElementaryModesWanted SignType

-- Only the second reaction can run backward. Consistency does not demand a negative flux
-- through the first, but the backward witness supplied by the theorem still uses it.
example : ∃ v ∈ fluxCone (0 : Matrix Bool Bool ℝ) {false}, v true < 0 ∧ v false ≠ 0 := by
  have h : IsConsistent (0 : Matrix Bool Bool ℝ) {false} := by
    intro i
    refine ⟨⟨fun _ => 1, ⟨by simp, fun _ _ => zero_le_one⟩, zero_lt_one⟩, ?_⟩
    intro hi
    refine ⟨fun j => if j = false then 0 else -1, ⟨by simp, ?_⟩, ?_⟩
    · rintro j rfl
      simp
    · simp [show i ≠ false from hi]
  obtain ⟨v, hv, hneg, hs⟩ := (h.full_support.1 true).2 (by simp)
  exact ⟨v, hv, hneg, hs false⟩

-- The positive sign is not an extension of the negative one.
example : IsFluxTopeSign (0 : Matrix Unit Unit ℝ) ∅ (fun _ => -1) := by
  refine ⟨⟨fun _ => -1, ⟨by simp, by simp⟩, ?_⟩, ?_⟩
  · funext i
    exact sign_neg neg_one_lt_zero
  · intro w _ he
    exact funext fun i => he i (by simp)

-- In the same network the zero sign is realised but can be extended.
example : ¬ IsFluxTopeSign (0 : Matrix Unit Unit ℝ) ∅ 0 := by
  intro h
  have he := h.2 (fun _ => -1) ⟨by simp, by simp⟩ (by simp)
  have hzero := congrFun he ()
  simp at hzero

-- With identity stoichiometry the zero flux is the sole steady state.
example : IsFluxTopeSign (1 : Matrix Unit Unit ℝ) ∅ 0 ∧
    ¬ IsConsistent (1 : Matrix Unit Unit ℝ) ∅ := by
  have hz : ∀ v ∈ fluxCone (1 : Matrix Unit Unit ℝ) ∅, v = 0 := by
    intro v hv
    simpa using hv.1
  constructor
  · refine ⟨⟨0, (fluxCone _ _).zero_mem, by ext; simp⟩, ?_⟩
    intro w hw _
    ext
    simp [hz w hw]
  · intro h
    obtain ⟨v, hv, hi⟩ := (h ()).1
    simp [hz v hv] at hi

end DomainsTest.Biology.Dynamics.FluxTopes
