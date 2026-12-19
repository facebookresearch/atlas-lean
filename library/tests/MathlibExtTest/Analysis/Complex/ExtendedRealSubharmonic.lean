/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ExtendedRealSubharmonic
import MathlibExt.Analysis.Complex.ContinuousSubharmonic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! # Tests for extended-real subharmonic functions on an open plane set -/

open MathlibExt.Analysis.Complex

namespace MathlibExtTest.Analysis.Complex.ExtendedRealSubharmonic

-- The constant `-∞` is subharmonic on every open set.
example {U : Set ℂ} (hU : IsOpen U) : IsSubharmonicOn (fun _ ↦ ⊥) U :=
  ⟨hU, fun _ _ ↦ bot_ne_top, upperSemicontinuousOn_const, fun _ _ _ _ _ _ _ _ _ _ ↦ bot_le⟩

-- A continuous subharmonic real function, viewed in `EReal`, is subharmonic.
example {u : ℂ → ℝ} {U : Set ℂ} (hu : Complex.IsContinuousSubharmonicOn u U) :
    IsSubharmonicOn (fun z ↦ (u z : EReal)) U := by
  obtain ⟨hU, hc, hcmp⟩ := hu
  refine ⟨hU, fun _ _ ↦ EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn hc).upperSemicontinuousOn,
    fun c R h hR hsub hh hhc hbdy z hz ↦ ?_⟩
  exact EReal.coe_le_coe_iff.2
    (hcmp c R h hR hsub hh hhc (fun ζ hζ ↦ EReal.coe_le_coe_iff.1 (hbdy ζ hζ)) z hz)

-- A function taking the value `+∞` somewhere in `U` is not subharmonic.
example {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : ¬ IsSubharmonicOn (fun _ ↦ ⊤) U :=
  fun h ↦ h.2.1 z hz rfl

end MathlibExtTest.Analysis.Complex.ExtendedRealSubharmonic
