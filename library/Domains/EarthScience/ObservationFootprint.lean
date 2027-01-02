/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.EarthScience.SpatialSupport
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Observation footprints

A reported location need not determine the material sampled. A footprint specifies that
material independently of the field, so it can also describe a prediction target.
-/

namespace WantedExt.EarthScience.ObservationFootprint

open MeasureTheory SpatialSupport

/-- A footprint in a domain `D` is either a finite family of sites in `D` with nonnegative
fractions summing to one, or a block in `D` of finite positive volume. Only a block needs
a volume measure. A quadrature grid is a finite footprint, not the block it approximates. -/
public inductive Footprint {S : Type*} (D : Set S) where
  | finite {m : ℕ} (s : Fin m → S) (a : Fin m → ℝ) (valid : IsObservationSupport D s a)
  | block [MeasureSpace S] (B : Set S) (inside : B ⊆ D) (positive : 0 < volume B)
      (finiteVolume : volume B < ⊤)

/-- An observation of a linearly averaged real field `Z` on `D` records its reported location,
measurement units, fixed footprint and measured value at each outcome. Use a single outcome
for a deterministic field. The location need not be a support site.

For finite support the value is the sum of the site values weighted by the fixed fractions.
For a block of finite positive volume, each realisation must be integrable on the block;
the value is its integral there divided by the block volume.

Sources: *Choosing the Discretization Level for Block Property Estimation*, “Discretization”
and “Composite Size”: each node represents a volume; the displayed block average uses equal
volumes. D. G. Rossiter, *An introduction to applied geostatistics*, Lecture 5, “Topic: Block
Kriging” and “Integration of semivariances for block kriging,” for a continuous block versus
its discretization. -/
public structure Observation {S Ω : Type*} (D : Set S) (Z : S → Ω → ℝ) where
  location : S
  units : String
  footprint : Footprint D
  value : Ω → ℝ
  measured : match footprint with
    | .finite s a _ => value = supportedValue s a Z
    | @Footprint.block _ _ μ B _ _ _ =>
      letI := μ
      ∀ ω, IntegrableOn (fun s => Z s ω) B ∧ value ω = ⨍ s in B, Z s ω

/-- The directed lag from `i` to `j` is the difference of their reported planar coordinates
in common length units, not the distance between them. -/
@[expose] public noncomputable def Observation.lag {Ω : Type*} {D : Set (ℝ × ℝ)}
    {Z : ℝ × ℝ → Ω → ℝ} (i j : Observation D Z) : ℝ × ℝ :=
  j.location - i.location

end WantedExt.EarthScience.ObservationFootprint
