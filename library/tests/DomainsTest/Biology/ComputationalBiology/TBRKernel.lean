/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TBRAgreementForest
import Domains.Biology.ComputationalBiology.TBRKernel

/-! # Tests for the `9k - 8` leaf kernel of TBR distance -/

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MetaMathlibExt.ComplexityTheory
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open WantedExt.Biology.TBRKernelWanted

variable {m m₁ k k₁ : ℕ} {T T' T₁ T₁' : TreeData} (hT : IsPhyloTree m T) (hT' : IsPhyloTree m T')
  (b : Bool)

-- A tree is at distance zero from itself, so "yes" is the only correct decision.
example (j : TBRDistanceInstance) : KernelOutputCorrect hT hT k (true, b, j) ↔ b = true := by
  have h : tbrDist (toTree hT) (toTree hT) ≤ k := by
    rw [tbrDist_eq_mafNumber, (mafNumber_isMetric _ _ (toTree hT)).1.mpr ⟨.refl, fun _ => rfl⟩]
    exact k.zero_le
  simp [KernelOutputCorrect, h]

-- An input with at most `9k - 8` leaves is a correct output for itself.
example (h : m ≤ 9 * k - 8) : KernelOutputCorrect hT hT' k (false, b, m, T, T', k) :=
  ⟨hT, hT', le_rfl, Iff.rfl, h⟩

-- No correct output has more leaves than the bound, or a larger parameter.
example (h : 9 * k - 8 < m₁) : ¬ KernelOutputCorrect hT hT' k (false, b, m₁, T₁, T₁', k₁) :=
  fun ⟨_, _, _, _, hm⟩ => hm.not_gt h

example (h : k < k₁) : ¬ KernelOutputCorrect hT hT' k (false, b, m₁, T₁, T₁', k₁) :=
  fun ⟨_, _, hk, _⟩ => hk.not_gt h

-- For the least parameter `k = 2`, an instance that is not decided has at most ten leaves left.
example : ∃ f : TBRDistanceInstance → Bool × Bool × TBRDistanceInstance, IsPolyTime f ∧
    ∀ (m : ℕ) (T T' : TreeData), IsPhyloTree m T → IsPhyloTree m T' →
      (f (m, T, T', 2)).1 = false → (f (m, T, T', 2)).2.2.1 ≤ 10 := by
  obtain ⟨f, hf, h⟩ := tbr_kernelization
  refine ⟨f, hf, fun m T T' hT hT' hd => ?_⟩
  have h := h m T T' 2 hT hT' le_rfl
  generalize f (m, T, T', 2) = o at h hd ⊢
  obtain ⟨d, a, m₁, T₁, T₁', k₁⟩ := o
  subst hd
  exact h.2.2.2.2
