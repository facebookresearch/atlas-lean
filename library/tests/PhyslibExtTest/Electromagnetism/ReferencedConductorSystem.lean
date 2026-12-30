/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Electromagnetism.ReferencedConductorSystem

/-!
# Tests for referenced conductors

## 1. Energy, charge and column order

These checks evaluate the formulas without assuming existence of unit-potential solutions.
-/

open Set MeasureTheory WantedExt.Physics WantedExt.Physics.ReferencedConductor

variable (n : ℕ) (hn : 1 ≤ n) (U : Fin n → Set Space)
  (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i))
  (ν : Fin n → Space → Space) (hν : ∀ i, HasC1BoundaryWithNormal (U i) (ν i))
  (hd : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))))
  (ref : Option (Set Space)) (hr : IsReference (fun i => closure (U i)) ref)
  (ε : Space → Tensor) (hε : IsPermittivity (region (fun i => closure (U i)) ref) ref ε)

local notation "system" => referenced_conductor_system n hn U hU ν
  (hboundary := hν) (hdisjoint := hd) ref hr ε (hε := hε)

local notation "K" => (fun k => closure (U k))

-- The j-th column uses the flux out of conductor i for the j-th potential.
example (v : Fin n → Space → ℝ) (hv : ∀ j, IsAdmissible K ref ε (v j) (Pi.single j 1))
    (i j : Fin n) :
    (system).val.capacitance v i j = -(∫ x in frontier (closure (U i)),
      inner ℝ (ν i x) (Matrix.toEuclideanLin (ε x)
        (gradientWithin (v j) (closure (region K ref)) x)) ∂(Measure.euclideanHausdorffMeasure 2)) :=
  ((system).property.2.2.1 v hv i j).trans (((system).property.2.1 _ _ (hv j)).1 i)

-- The identically zero potential is admissible and has no energy for either reference.
example : (system).val.energy (fun _ => 0) = 0 := by
  have h : IsAdmissible K ref ε (fun _ => 0) (fun _ => 0) := by
    refine ⟨contDiffOn_const, contDiffOn_const, ?_, fun _ _ _ => rfl, ?_⟩
    · intro x _
      simp [gradientWithin]
    · cases ref with
      | some G => exact fun _ _ => rfl
      | none =>
        refine ⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
        intro x _ _
        simp [gradientWithin]
  rw [((system).property.2.1 _ _ h).2]
  simp [gradientWithin]
