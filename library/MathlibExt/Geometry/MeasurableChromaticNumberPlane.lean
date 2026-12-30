/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Measurable chromatic number of the plane
-/

namespace EuclideanGeometry

open MeasureTheory

/-- **Measurable chromatic number of the plane.** This is the least positive integer $k$ for
which the Euclidean plane admits a coloring with $k$ colors such that points at distance one
receive different colors and each color class is Lebesgue measurable (measurable in the
completion of planar volume). Colors may be unused. The infimum is taken in the extended
natural numbers, with value $\infty$ if no finite palette works.

Source: [G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density of planar
sets avoiding unit distances* (arXiv v3, §1, pp. 1–2, definition of the measurable chromatic
number)][ambrus2024density] (not read; unverified). -/
@[expose] public noncomputable def measurableChromaticNumberPlane : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {k : ℕ | 0 < k ∧ ∃ c : EuclideanSpace ℝ (Fin 2) → Fin k,
      (∀ u v, dist u v = 1 → c u ≠ c v) ∧ ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume})

end EuclideanGeometry
