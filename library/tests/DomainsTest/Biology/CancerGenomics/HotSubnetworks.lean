/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.HotSubnetworks

/-! Tests for membership in the family of hot subnetworks. -/

open WantedExt.Biology.HotSubnetworksWanted

section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, 0 < G.degree v)
  (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (h : V → ℝ) (hh : ∀ i, 0 ≤ h i)
  (δ : ℝ) (hδ : 0 < δ)

example (v : V) :
    letI := hotQuiver G β h δ
    {w | Quiver.StronglyConnectedComponent.mk w = Quiver.StronglyConnectedComponent.mk v} ∈
      (hotSubnetworks G hG β hβ₀ hβ₁ h hh δ hδ).val := by
  let _ : Quiver V := hotQuiver G β h δ
  exact ((hotSubnetworks G hG β hβ₀ hβ₁ h hh δ hδ).property _).2 ⟨⟨v, rfl⟩, _, rfl⟩

example : (∅ : Set V) ∉ (hotSubnetworks G hG β hβ₀ hβ₁ h hh δ hδ).val := by
  intro hmem
  have hn := (((hotSubnetworks G hG β hβ₀ hβ₁ h hh δ hδ).property ∅).1 hmem).1
  exact Set.not_nonempty_empty hn

end
