/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpenPatterns
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Dimension and nonemptiness in the open-pattern bound -/

open MetaMathlibExt Asymptotics Filter Set

-- A slab disjoint from the coordinate plane still forces cubic growth, even when only
-- its rational points are forbidden. A quadratic upper bound cannot hold.
private def slab : Set (Fin 3 → ℝ) := {p | p 2 ∈ Ioo 1 2}

example : ¬ (fun n : ℝ ↦ opxD 3 n {p ∈ slab | ∀ i, ∃ q : ℚ, p i = q}) =O[atTop]
    (fun n : ℝ ↦ n ^ 2) := by
  have hopen : IsOpen slab := isOpen_Ioo.preimage (continuous_apply _)
  have hne : slab.Nonempty := ⟨fun _ ↦ 3 / 2, by change (1 : ℝ) < 3 / 2 ∧ 3 / 2 < 2; norm_num⟩
  have h := (opxD_open_isTheta (by decide : 2 ≤ 3) hopen hne).2.isBigO_symm
  have hpow := isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by decide : 2 < 3)
  have hn : ∀ᶠ n : ℝ in atTop, n ^ 2 ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ pow_ne_zero _ hn.ne'
  exact fun hquad ↦ hpow.not_isBigO hn.frequently (h.trans hquad)

-- The empty pattern is open but its extremal volume is identically zero.
example : ¬ (fun n : ℝ ↦ opxD 2 n ∅) =Θ[atTop] (fun n : ℝ ↦ n ^ 2) := by
  intro h
  have hz := h.isBigO_symm
  simp only [opxD_empty, isBigO_zero_right_iff] at hz
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and hz).exists
  exact (pow_ne_zero 2 hn.ne') he
