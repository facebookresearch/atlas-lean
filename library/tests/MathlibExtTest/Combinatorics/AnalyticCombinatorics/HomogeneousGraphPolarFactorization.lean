/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.AnalyticCombinatorics.HomogeneousGraphPolarFactorization

/-! # Tests for the angular form of a homogeneous complex graph -/

open MeasureTheory
open scoped ContDiff

namespace MathlibExtTest.Combinatorics.HomogeneousGraphPolarFactorization

-- Apply the theorem to the identity map in dimension 1 (n = 0) and dimension 2 (n = 1).
example :
    let E := EuclideanSpace ℝ (Fin 1)
    let S := Metric.sphere (0 : E) 1
    let Φ : ℝ × E → Fin 1 → ℂ := fun p i =>
      (id (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin 1 → ℝ) (v : Fin 1 → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ 0 * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) :=
  MathlibExt.Combinatorics.homogeneousGraph_polarFactorization 0 id contDiff_id.contDiffOn
    (fun _ _ _ _ => rfl)

example :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := Metric.sphere (0 : E) 1
    let Φ : ℝ × E → Fin 2 → ℂ := fun p i =>
      (id (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin 2 → ℝ) (v : Fin 2 → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ 1 * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) :=
  MathlibExt.Combinatorics.homogeneousGraph_polarFactorization 1 id contDiff_id.contDiffOn
    (fun _ _ _ _ => rfl)

-- Check a non-identity positively 1-homogeneous map: η(x) = 2 • x in dimension 2.
example :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := Metric.sphere (0 : E) 1
    let η : E → E := fun x => (2 : ℝ) • x
    let Φ : ℝ × E → Fin 2 → ℂ := fun p i =>
      (η (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin 2 → ℝ) (v : Fin 2 → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ 1 * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) :=
  MathlibExt.Combinatorics.homogeneousGraph_polarFactorization 1 (fun x => (2 : ℝ) • x)
    (contDiff_id.const_smul (2 : ℝ)).contDiffOn
    (fun r _ x _ => smul_comm (2 : ℝ) r x)

#print axioms MathlibExt.Combinatorics.homogeneousGraph_polarFactorization

end MathlibExtTest.Combinatorics.HomogeneousGraphPolarFactorization
