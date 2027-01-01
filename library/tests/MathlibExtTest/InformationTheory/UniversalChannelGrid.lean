/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniversalChannelGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open MeasureTheory InformationTheory

namespace UniversalChannelGridTest

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

example (n : ℕ) (hn : 0 < n) (F : Set (Bool → PMF Bool)) :
    ∃ S : Finset (Bool → PMF Bool), (∀ V ∈ S, V ∈ F) ∧
      S.card ≤ (n ^ 2 + 1) ^ 4 ∧
      ∀ (m : ℕ) (enc : Fin m → Fin n → Bool)
        (dec : (Fin n → Bool) → Fin m) (ε : ℝ),
        (∀ V ∈ S, ∀ j, (Measure.pi (fun i => (V (enc j i)).toMeasure)).real
          {y | dec y ≠ j} ≤ ε) →
        ∀ W ∈ F, ∀ j, (Measure.pi (fun i => (W (enc j i)).toMeasure)).real
          {y | dec y ≠ j} ≤ ε + 1 / (n : ℝ) := by
  classical
  obtain ⟨S, hSF, hc, hnet⟩ := universal_channel_grid F (n ^ 2) (pow_pos hn 2)
  refine ⟨S, hSF, ?_, ?_⟩
  · simpa [Fintype.card_bool] using hc
  · intro m enc dec ε hcode W hW j
    obtain ⟨V, hV, hclose⟩ := hnet W hW
    have h := hclose n (enc j) {y | dec y ≠ j}
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have herr : (n : ℝ) *
        ((Fintype.card Bool : ℝ) * (1 / ((n ^ 2 : ℕ) : ℝ)) / 2) = 1 / (n : ℝ) := by
      rw [Fintype.card_bool, Nat.cast_pow]
      push_cast
      field_simp [hn']
    rw [herr] at h
    linarith only [(abs_le.mp h).2, hcode V hV j]


end UniversalChannelGridTest
