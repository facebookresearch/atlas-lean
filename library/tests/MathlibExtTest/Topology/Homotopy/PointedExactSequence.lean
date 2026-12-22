/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.PointedExactSequence
import Mathlib.Order.SuccPred.Nat
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Tests of pointed-set exactness
-/

open CategoryTheory Set

namespace MathlibExtTest.PointedExactSequence

-- Two terms have no middle term, even if their arrow is the identity on a nontrivial set.
example : Pointed.IsExactSequence (ι := Fin 2) (fun _ ↦ Pointed.of false) (fun ⦃_ _⦄ _ ↦ 𝟙 _) := by
  intro i j k h₁ h₂
  have := h₁.lt; have := h₂.lt; omega

-- The same identity arrows on an infinite sequence fail exactness: the non-basepoint belongs
-- to the incoming image, but not to the fiber of the outgoing arrow over the basepoint.
example : ¬ Pointed.IsExactSequence (ι := ℕ) (fun _ ↦ Pointed.of false) (fun ⦃_ _⦄ _ ↦ 𝟙 _) := by
  intro h
  have hx := h (i := 2) (j := 1) (k := 0) (by simp) (by simp)
  exact Bool.noConfusion ((hx true).mpr ⟨true, rfl⟩)

-- An infinite exact sequence with neither surjective nor injective differentials.
example : let A := Pointed.of (false, false)
    let d : A ⟶ A := ⟨fun (p : Bool × Bool) ↦ (p.2, false), rfl⟩
    Pointed.IsExactSequence (ι := ℕ) (fun _ ↦ A) (fun ⦃_ _⦄ _ ↦ d) := by
  dsimp only
  intro i j k h₁ h₂ p
  change ((p.2, false) = (false, false)) ↔ ∃ z : Bool × Bool, (z.2, false) = p
  constructor
  · intro h; exact ⟨(false, p.1), Prod.ext rfl (congrArg Prod.fst h).symm⟩
  · rintro ⟨z, hz⟩; rw [← hz]

-- A homotopy fiber need not agree with the strict fiber: a constant zero map misses 1 in ℝ,
-- but the projection from its homotopy fiber over 1 meets the component of the source point.
example : let f : TopCat.of Unit ⟶ TopCat.of ℝ := TopCat.const 0
    (1 : ℝ) ∉ range f ∧ ZerothHomotopy.mk () ∈
      range (TopCat.zerothHomotopyMap (TopCat.homotopyFiberToTotal f 1)) := by
  intro f
  refine ⟨fun ⟨u, h⟩ ↦ zero_ne_one h, ?_⟩
  rw [TopCat.range_zerothHomotopyMap_homotopyFiberToTotal]
  exact Subsingleton.elim _ _

end MathlibExtTest.PointedExactSequence
