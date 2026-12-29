/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Configuration.IntervalSimplex

noncomputable section

open scoped unitInterval
open unitInterval

-- The three-point ordered simplex `0 ≤ x ≤ y ≤ z ≤ 1` of Budney–Gabai's Notation 12.4 is
-- compact and contractible.
example : CompactSpace (OrderedSimplex 3) := inferInstance
example : ContractibleSpace (OrderedSimplex 3) := inferInstance

/-- The intervals `U₁ = [1/8, 3/8]`, `U₂ = [7/16, 5/8]` and the point `a₃ = 3/4`. -/
def leftEnds : Fin 3 → I := ![⟨1 / 8, by norm_num⟩, ⟨7 / 16, by norm_num⟩, ⟨3 / 4, by norm_num⟩]

/-- Right endpoints of the intervals in `leftEnds`. -/
def rightEnds : Fin 3 → I := ![⟨3 / 8, by norm_num⟩, ⟨5 / 8, by norm_num⟩, ⟨3 / 4, by norm_num⟩]

lemma leftEnds_le_rightEnds : ∀ i, leftEnds i ≤ rightEnds i := by
  intro i
  fin_cases i <;> simp [leftEnds, rightEnds, ← Subtype.coe_le_coe] <;> norm_num

lemma rightEnds_lt_leftEnds : ∀ i j, i < j → rightEnds i < leftEnds j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [leftEnds, rightEnds, ← Subtype.coe_lt_coe] at hij ⊢ <;>
    norm_num

-- Lemma 12.13: for an embedded interval, every point of the simplex is ready.
example {X : Type*} {γ : I → X} (hγ : Function.Injective γ) (p : OrderedSimplex 3) {t : I}
    (ht : 0 < t) :
    Function.Injective (γ ∘ (OrderedSimplex.lineMap p
      (OrderedSimplex.clip leftEnds rightEnds leftEnds_le_rightEnds rightEnds_lt_leftEnds p)
      t).1) :=
  OrderedSimplex.injective_comp_lineMap_clip _ _ _ _ hγ p ht

-- The clipping fixes the third coordinate at the point `a₃ = 3/4`.
example (p : OrderedSimplex 3) :
    (OrderedSimplex.clip leftEnds rightEnds leftEnds_le_rightEnds rightEnds_lt_leftEnds p).1 2 =
      ⟨3 / 4, by norm_num⟩ := by
  have h := clip_mem leftEnds rightEnds leftEnds_le_rightEnds p.1 2
  simp only [leftEnds, rightEnds] at h
  exact le_antisymm h.2 h.1
