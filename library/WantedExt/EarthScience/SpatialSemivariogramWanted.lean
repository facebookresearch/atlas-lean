/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.EarthScience.SpatialSemivariogram
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Scalar semivariogram characterization on Euclidean space -/

@[expose] public section

open MeasureTheory

namespace Domains.EarthScience.SpatialSemivariogram

/-- A real function on `ℝᵈ` is zero at zero, even, and conditionally negative definite
exactly when it is half the increment variance of a real random field on a probability
space, with square-integrable, centered increments and variance depending only on lag.
No continuity or isotropy of the function is assumed.

Derived here: the zero- and one-site contrast tests are vacuous, so quantifying over all
finite lists is equivalent to the source's quantification over lists of length at least two.
In the scalar case Theorem 2.2 gives a centered Gaussian witness, so its increments have
zero mean as required here.

Source: C. Dörr and M. Schlather, *Characterization theorems for pseudo cross-variograms*,
<https://doi.org/10.1017/jpr.2022.133>, §1 (variance convention), §2 (scalar criterion), and
Theorem 2.2 with `m = 1`; open version <https://arxiv.org/abs/2112.02595v1>. -/
theorem_wanted isAdmissible_iff_exists_semivariogram {d : ℕ}
    (γ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissible γ ↔ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI := mΩ
      ∃ (μ : Measure Ω) (hμ : IsProbabilityMeasure μ),
        letI := hμ
        ∃ Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ,
          HasCenteredLagIncrements μ Z ∧ semivariogram μ Z = γ

end Domains.EarthScience.SpatialSemivariogram
