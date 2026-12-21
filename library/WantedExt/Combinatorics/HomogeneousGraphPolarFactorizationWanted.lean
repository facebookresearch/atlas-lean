/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The angular form of a homogeneous complex graph -/

open MeasureTheory
open scoped ContDiff

namespace WantedExt.Combinatorics

/-- In dimension `n + 1`, suppose `η` is smooth off zero and scales linearly under positive
real dilations there. Its value at zero is arbitrary. For `t > 0` and unit `θ`, the pullback
of the complex coordinate volume form by `Φ(t, θ) = η(tθ) + i tθ` is `t^n dt ∧ σ`, where
`σ` is a continuous complex `n`-form on the sphere with finite total variation.

We represent `σ` by its coefficient `a` relative to outward area, so finite variation means
integrability of `a` for spherical area measure. Both sides are evaluated on arbitrary
vectors `(s j, v j)` with `v j` tangent at `θ`. The complex determinant evaluates the pullback;
the real determinant with columns `s j • θ + v j` evaluates `dt` wedged with outward area
(normal first), including on the zero-dimensional sphere.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
expanded second edition (§11.3, proof of Lemma 11.37(i), authors' PDF p. 381)][pemantle2024acsv].
The source uses a finite angular measure on a cone; it does not prove the continuous-form
statement for arbitrary smooth homogeneous graphs. -/
theorem_wanted homogeneousGraph_polarFactorization (n : ℕ)
    (η : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hsmooth : ContDiffOn ℝ ∞ η {0}ᶜ)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x, x ≠ 0 → η (r • x) = r • η x) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let Φ : ℝ × E → Fin (n + 1) → ℂ := fun p i =>
      (η (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ n * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ)

end WantedExt.Combinatorics
