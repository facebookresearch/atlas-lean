/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Convex.OriginSymmetric
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import MathlibExt.Geometry.SymmetricMahlerVolume.AmbientSpace

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- Nonnegative bases of universal factorial-normalized Mahler lower bounds. -/
def IsAdmissibleMahlerBase (c : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ K : Set (AmbientSpace n),
      Convex ℝ K → IsCompact K → (0 : AmbientSpace n) ∈ interior K →
      MetaMathlibExt.IsOriginSymmetric K →
        c ^ n ≤ (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K)

/-- The supremum of dimension-independent nonnegative Mahler bases. -/
noncomputable def mahlerVolumeProductConstant : ℝ≥0∞ :=
  sSup {c | IsAdmissibleMahlerBase c}

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
