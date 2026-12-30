/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.CellularCompactHomotopies
import Mathlib.Tactic

noncomputable section

open Set Topology ContinuousMap CWContraction

-- A non-null map from a CW complex guarantees a compact subset of the target whose
-- inclusion is not nullhomotopic, even when the CW complex itself is noncompact.
example {X Y : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} [CWComplex A]
    [TopologicalSpace Y] (f : C(A, Y)) (z : Y) (bad : ¬f.Nullhomotopic) :
    ∃ K : Set Y, IsCompact K ∧ ¬(subtypeVal K).Nullhomotopic := by
  by_contra! h; exact bad ⟨z, homotopic_of_compact_null f (.const A z) h⟩

section Skeleta

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {C B : Set X}
  [RelCWComplex C B]

-- The skeletal point maps are the characteristic maps, read in the skeleton.
example {n : ℕ} (i : RelCWComplex.cell C n) (t : Metric.closedBall (0 : Fin n → ℝ) 1) :
    (skeletonPointOfDisk i t).val = (characteristicDiskMap i t).val := rfl

example (n : ℕ) (i : RelCWComplex.cell C (n + 1)) (s : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
    (skeletonPointOfSphere n i s).val = RelCWComplex.map (n + 1) i s := rfl

example {m n : ℕ} (h : m ≤ n) (x : RelCWComplex.skeleton C m) :
    (skeletonInclusion h x).val = x.val := rfl

-- A constant function passes the cellwise continuity test.
example (y : Y) : Continuous (fun _ : C ↦ y) :=
  continuous_of_comp_characteristicDiskMap _ continuous_const fun _ _ ↦ continuous_const

-- Constant data extend over the next skeleton, keeping the old values.
example (n : ℕ) (y : Y) : ∃ F : C(RelCWComplex.skeleton C ((n + 1 : ℕ) : ℕ∞), Y),
    ∀ x, F (skeletonInclusion (Nat.le_succ n) x) = y :=
  (exists_extension_skeleton_succ n (.const _ y) (fun _ ↦ .const _ y) fun _ _ ↦ rfl).imp
    fun _ h ↦ h.1

end Skeleta

end
