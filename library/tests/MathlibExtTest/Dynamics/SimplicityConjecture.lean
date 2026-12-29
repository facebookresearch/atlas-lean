/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.SimplicityConjecture

import Mathlib.Tactic

/-!
# Tests for the simplicity conjecture

The identity lies in the group of area-preserving homeomorphisms of the disc supported in its
interior. The half turn preserves the area but moves every point of the boundary circle, so it does
not. Since the group is not simple, it has a normal subgroup other than the trivial one and itself
as soon as it is not trivial.
-/

namespace MathlibExtTest.Dynamics.SimplicityConjecture

open Function MeasureTheory
open MathlibExt.Dynamics.SimplicityConjectureWanted.SimplicityConjecture

example : (1 : 𝔻 ≃ₜ 𝔻) ∈ Homeo := one_mem _

/-- The half turn `x ↦ -x` of the disc. -/
private def halfTurn : 𝔻 ≃ₜ 𝔻 :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).subtype fun x => by simp

example : halfTurn ∉ Homeo := by
  intro h
  have hx : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ 𝔻 := by simp
  have hne : halfTurn ⟨_, hx⟩ ≠ ⟨_, hx⟩ := by
    intro he
    have h0 := congrArg (fun y : 𝔻 => y.1 0) he
    simp only [halfTurn, Homeomorph.subtype_apply_coe, Homeomorph.coe_neg, PiLp.neg_apply] at h0
    norm_num at h0
  have hs : (⟨_, hx⟩ : 𝔻) ∈ fixedSupport halfTurn := by
    rw [fixedSupport_def]
    exact subset_closure hne
  simpa using h.2 hs

example [Nontrivial Homeo] : ∃ N : Subgroup Homeo, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_contra h
  push Not at h
  refine theorem_1_2 ⟨fun N hN => ?_⟩
  by_cases hb : N = ⊥
  · exact Or.inl hb
  · exact Or.inr (h N hN hb)

end MathlibExtTest.Dynamics.SimplicityConjecture
