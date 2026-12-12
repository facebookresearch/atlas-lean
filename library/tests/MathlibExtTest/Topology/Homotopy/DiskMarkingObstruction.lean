/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DiskMarkingObstruction
import Mathlib.Tactic

/-! Removing the unique point in dimension zero gives the same empty marking. -/

open TopPair.ClosedMark CategoryTheory Set Topology Metric
noncomputable section
namespace DiskMarkingTest

-- At a removed *boundary* point the pairs are still inequivalent, but even a forward
-- pair map with identity ambient map is impossible. This is different from a center puncture.
example (m : ℕ) (z : TopCat.diskBoundary.{0} (m + 1)) :
    let i := TopCat.diskBoundaryInclusion.{0} (m + 1)
    let P := TopPair.of i (IsEmbedding.inclusion (sphere_subset_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1))).uliftMap
    let Q := TopPair.ofSubset (X := TopCat.disk (m + 1)) {i z}ᶜ
    (¬ Nonempty (TopPair.HomotopyEquiv P Q)) ∧ ¬ ∃ f : P ⟶ Q, TopPair.Hom.fst f = 𝟙 P.fst := by
  intro i P Q
  refine ⟨disk_puncture m (i z), ?_⟩
  rintro ⟨f, hf⟩
  have a := ConcreteCategory.congr_hom f.w z
  change (TopPair.Hom.snd f z).val = TopPair.Hom.fst f (i z) at a
  rw [hf] at a
  exact (TopPair.Hom.snd f z).property a

-- Dimension zero is genuinely excluded from the obstruction. On the one-point closed
-- disk the boundary and the complement of its only point are both empty markings.
example (p : TopCat.disk.{0} 0) : Nonempty (TopPair.HomotopyEquiv
    (TopPair.of (TopCat.diskBoundaryInclusion.{0} 0) (IsEmbedding.inclusion
      (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 0))) (ε := 1))).uliftMap)
    (TopPair.ofSubset (X := TopCat.disk 0) {p}ᶜ)) := by
  let R := TopPair.of (TopCat.diskBoundaryInclusion.{0} 0) (IsEmbedding.inclusion
    (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 0))) (ε := 1))).uliftMap
  have : Subsingleton (TopCat.disk.{0} 0) := inferInstanceAs
    (Subsingleton (ULift (closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)))
  have e : range R.map = {p}ᶜ := by
    apply Set.ext; intro x
    constructor
    · rintro ⟨y, rfl⟩; have hn := mem_sphere_zero_iff_norm.mp y.down.2
      rw [Subsingleton.elim y.down.val 0, norm_zero] at hn; exact (zero_ne_one hn).elim
    · intro h; exact (h (Subsingleton.elim (α := TopCat.disk.{0} 0) x p)).elim
  exact ⟨TopPair.HomotopyEquiv.ofIso ((TopPair.rangeIso R) ≪≫
    eqToIso (congrArg (TopPair.ofSubset (X := TopCat.disk 0)) e))⟩

end DiskMarkingTest
