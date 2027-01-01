/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Geometry.ArtGalleryProblem
import Mathlib.Analysis.Convex.Basic

/-! # Tests for the art gallery problem -/

namespace Cslib.Algorithms.Lean.Geometry.ArtGallery

/-- In a convex set, the singleton of any one of its points is a guard set. -/
private theorem isGuardSet_singleton_of_convex {P : Set (ℝ × ℝ)} (hP : Convex ℝ P)
    {p : ℝ × ℝ} (hp : p ∈ P) : IsGuardSet P {p} := by
  refine (isGuardSet_iff P {p}).2 ⟨Set.singleton_subset_iff.2 hp, fun q hq => ⟨p, rfl, ?_⟩⟩
  exact (seeEachOther_iff_segment_subset hq hp).2 (hP.segment_subset hq hp)

/-- A nonempty set has no empty guard set. -/
example {P : Set (ℝ × ℝ)} (hP : P.Nonempty) : ¬ IsGuardSet P ∅ := by
  intro h
  obtain ⟨p, hp⟩ := hP
  obtain ⟨g, hg, -⟩ := ((isGuardSet_iff P ∅).1 h).2 p hp
  exact hg

/-- In a convex set, the singleton of any one of its points is an optimal guard set. -/
example {P : Set (ℝ × ℝ)} (hP : Convex ℝ P) {p : ℝ × ℝ} (hp : p ∈ P) :
    IsOptimalGuardSet P {p} := by
  refine (isOptimalGuardSet_iff P {p}).2 ⟨isGuardSet_singleton_of_convex hP hp, fun G' hG' => ?_⟩
  obtain ⟨g, hg, -⟩ := ((isGuardSet_iff P G').1 hG').2 p hp
  rw [Set.encard_singleton]
  exact Set.one_le_encard_iff_nonempty.2 ⟨g, hg⟩

/-- Two points that see each other in a set, seen in the other order, still see each other. -/
example {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (h : SeeEachOther P p q) : SeeEachOther P q p := by
  rw [seeEachOther_iff] at h ⊢
  intro z hz hsbtw
  exact h hz (sbtw_comm.1 hsbtw)

/-- Two points of a set that see each other in it have their closed segment in the set. -/
example {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (h : SeeEachOther P p q) :
    segment ℝ q p ⊆ P := by
  rw [segment_symm]
  exact (seeEachOther_iff_segment_subset hp hq).1 h

/-- The art gallery problem accepts the encoding of a yes-instance. -/
example (x : Instance) (hx : x.IsYes) :
    artGalleryDec (MetaMathlibExt.BitstringEncoding.bitEncode x) = true :=
  (artGalleryDec_bitEncode x).2 hx

/-- An instance asking for a negative number of guards is a no-instance. -/
example (cs : List (ℚ × ℚ)) (g : ℤ) (hg : g < 0) : ¬ Instance.IsYes (cs, g) := by
  rw [Instance.isYes_iff]
  rintro ⟨P, -, G, -, -, hG⟩
  omega

end Cslib.Algorithms.Lean.Geometry.ArtGallery
