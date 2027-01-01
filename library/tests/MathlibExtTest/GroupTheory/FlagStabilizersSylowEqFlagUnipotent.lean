/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Dimension.Finite
import MathlibExt.GroupTheory.FlagStabilizersSylowEqFlagUnipotent

open Module WantedExt.GroupTheory.FlagStabilizersWanted

variable (p : ℕ) [Fact p.Prime] (W : Type*) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W]

-- In dimension zero the unique flag has no successive quotients to constrain its group.
example (hzero : finrank (ZMod p) W = 0) :
    ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W),
      (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = Set.univ := by
  let V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W := fun _ => ⊥
  have hd (i) : finrank (ZMod p) (V i) = i.val := by
    have hi := i.isLt
    simp only [V, finrank_bot]
    omega
  obtain ⟨P, hP⟩ := (sylow_eq_flagUnipotent p W).1 V ⟨monotone_const, hd⟩
  refine ⟨P, hP.trans (Set.eq_univ_of_forall fun g => ⟨?_, ?_⟩)⟩
  · simp [V]
  · intro i
    have hi := i.isLt
    omega

-- A Sylow subgroup in positive dimension fixes an entire line pointwise, not just setwise.
example (hpos : 0 < finrank (ZMod p) W) (P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W)) :
    ∃ L : Submodule (ZMod p) W, finrank (ZMod p) L = 1 ∧
      ∀ g ∈ P, ∀ x ∈ L, (g : W →ₗ[ZMod p] W) x = x := by
  obtain ⟨V, ⟨_, hd⟩, hP⟩ := (sylow_eq_flagUnipotent p W).2.1 P
  let i : Fin (finrank (ZMod p) W) := ⟨0, hpos⟩
  have hbot : V i.castSucc = ⊥ := Submodule.finrank_eq_zero.mp (hd i.castSucc)
  refine ⟨V i.succ, hd i.succ, fun g hg x hx => ?_⟩
  have hg' := Set.ext_iff.mp hP g |>.mp hg
  exact sub_eq_zero.mp (by simpa [hbot] using hg'.2 i x hx)
