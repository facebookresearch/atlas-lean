/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting the incidences of a formula graph

Per occurrence there are three unguarded switches and four connectors, each with three
neighbours. There are also nine pins, each with 23 unguarded vertices of degree four.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Internal.Gadget

namespace Internal.Reduction

variable {m : ℕ}

private theorem switch_card (lit : Occ m → ℕ × Bool) (j : Switch m) :
    (neighbors lit (.inl j)).card = 3 := by
  simp only [neighbors, Finset.card_triple_eq_three_iff]
  refine ⟨fun e => (prev_ne lit j).symm (Sum.inl.inj (Sum.inl.inj e)), ?_⟩
  exact ⟨(switchPort_ne_switch j j).symm, (switchPort_ne_switch j _).symm⟩

private theorem connector_card (lit : Occ m → ℕ × Bool) (z : Connector m) :
    (neighbors lit (.inr (.inl z))).card = 3 := by
  rcases z with ⟨o, i⟩ | ⟨o, i⟩
  · by_cases hi : i = 0 <;>
      simp [neighbors, connectorNeighbors, hi, pinVertex]
  · simp [neighbors, connectorNeighbors, pinVertex]

private theorem pin_card (lit : Occ m → ℕ × Bool) (r : Pin m × Fin 23) :
    (neighbors lit (.inr (.inr r))).card = 4 := by
  obtain ⟨p, i⟩ := r
  let slots (j : Fin 23) : Finset (Fin 24) :=
    {j.castSucc, pinEnd (j + 1), (j + 4).castSucc, pinEnd (j + 10)}
  have hslots : ∀ j, (slots j).card = 4 := by decide +kernel
  have he : pinNeighbors p i = (slots i).image (pinVertex p) := by
    simp only [slots, pinNeighbors, Finset.image_insert, Finset.image_singleton]
  rw [neighbors, he, Finset.card_image_of_injective _ (pin_inj p), hslots]

/-- A graph built from `m` triples has 849 unguarded-to-guarded incidences per occurrence. -/
public theorem card_neighborhoods (m : ℕ) (lit : Occ m → ℕ × Bool) :
    Fintype.card (Σ u : U m, ↥(neighbors lit u)) = 849 * (3 * m) := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.card_coe, switch_card, connector_card, pin_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  simp only [Switch, Occ, Connector, PairIdx, Pin, Limited, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin]
  omega

end Internal.Reduction

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
