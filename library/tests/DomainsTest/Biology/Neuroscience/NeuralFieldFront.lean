/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.NeuralFieldFront

/-! # Tests for travelling fronts in a bistable neural field -/

namespace DomainsTest.Biology.Neuroscience.NeuralFieldFront

open WantedExt.Biology.Neuroscience.NeuralFieldFrontWanted

open MeasureTheory

variable {w f : ℝ → ℝ} {a m b : ℝ}

example (hw : IsNeuralKernel w) (hf : IsBistable f a m b) :
    ∃! c : ℝ, ∃ U, IsTravellingFront w f a b c U := by
  obtain ⟨c, U, hU, hu, _⟩ := existsUnique_travellingFront hw hf
  exact ⟨c, ⟨U, hU⟩, fun d ⟨V, hV⟩ => (hu d V hV).1⟩

example (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    {c d : ℝ} {U V : ℝ → ℝ} (hU : IsTravellingFront w f a b c U)
    (hV : IsTravellingFront w f a b d V) :
    ∃ s : ℝ, ∀ x t, V (x - d * t) = U (x + s - c * t) := by
  obtain ⟨_, _, _, hu, _⟩ := existsUnique_travellingFront hw hf
  obtain ⟨hc, r, hr⟩ := hu c U hU
  obtain ⟨hd, s, hs⟩ := hu d V hV
  refine ⟨s - r, fun x t => ?_⟩
  rw [hr, hs, hd, hc]
  congr 1
  ring

example (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (h : 0 < ∫ u in a..b, (f u - u)) :
    ∃ c > 0, ∃ U, IsTravellingFront w f a b c U ∧ ∀ x, U x ≤ U (x - c) := by
  obtain ⟨c, U, hU, _, hp, _⟩ := existsUnique_travellingFront hw hf
  have hc := hp.mpr h
  exact ⟨c, hc, U, hU, fun x => hU.1 (sub_le_self x hc.le)⟩

example (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (h : (∫ u in a..b, (f u - u)) = 0) :
    ∃ U, IsTravellingFront w f a b 0 U ∧ ∀ x, U x = ∫ y, w (x - y) * f (U y) := by
  obtain ⟨c, U, hU, _, _, hz⟩ := existsUnique_travellingFront hw hf
  rw [hz.mpr h] at hU
  refine ⟨U, hU, fun x => ?_⟩
  have hd := hU.2.2.2 x 0
  simp only [zero_mul, sub_zero] at hd
  linarith [hd.unique (hasDerivAt_const (0 : ℝ) (U x))]

example (hw : IsNeuralKernel w) (hf : IsBistable f a m b)
    (h : (∫ u in a..b, (f u - u)) < 0) :
    ∃ c < 0, ∃ U, IsTravellingFront w f a b c U ∧ ∀ x, U (x - c) ≤ U x := by
  obtain ⟨c, U, hU, _, hp, hz⟩ := existsUnique_travellingFront hw hf
  have hc : c < 0 :=
    lt_of_le_of_ne (le_of_not_gt (fun h' => h.not_gt (hp.mp h'))) (fun h' => h.ne (hz.mp h'))
  exact ⟨c, hc, U, hU, fun x => hU.1 (by linarith : x ≤ x - c)⟩

end DomainsTest.Biology.Neuroscience.NeuralFieldFront
