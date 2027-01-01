/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.MirroredPerturbations
import Mathlib.Tactic.NormNum

/-!
# Tests for mirrored perturbations

Two parameters, the centre `0`, the slope `g = (1, 0)` and the perturbation size `σ = 1`.

* With the value `1` at the centre and the baseline `0`, the one-sided error is `5`, the mirrored
  error is `3`, and two independent perturbations give `5/2 < 3`.
* With the value `3` at the centre, the one-sided error is `21`, and the error of the mirrored pair
  is smaller than that of two independent perturbations.
* The even term `x₁²` disappears from the mirrored estimate, whose error stays `3`.
* Edge cases: the size `σ = -1` gives the same one-sided error; the baseline equal to the value at
  the centre gives two independent perturbations half the error of a mirrored pair; in dimension `0`
  both errors vanish.

Every hypothesis is proved.
-/

@[expose] public section

namespace MathlibExt.Probability.MirroredPerturbationsTests

open MeasureTheory ProbabilityTheory MathlibExt.Probability.MirroredPerturbations

-- The slope `(1, 0)`.
private def g : Fin 2 → ℝ := ![1, 0]

-- A linear objective with the value `c` at `0`.
private def lin (c : ℝ) (y : Fin 2 → ℝ) : ℝ := c + y 0

private lemma hlin (c : ℝ) : ∀ y, lin c (0 + y) = c + ∑ i, g i * y i := fun y => by
  simp [lin, g, Fin.sum_univ_two]

private lemma sum_g : ∑ i, g i ^ 2 = 1 := by simp [g, Fin.sum_univ_two]

-- The one-sided error `5`, the mirrored error `3`, and `5/2` for two independent perturbations.
example :
    ∫ x, ∑ i, (oneSided (lin 1) 0 1 0 x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 5 ∧
    ∫ x, ∑ i, (mirrored (lin 1) 0 1 x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 3 ∧
    ∫ p, ∑ i, ((oneSided (lin 1) 0 1 0 p.1 i + oneSided (lin 1) 0 1 0 p.2 i) / 2 - g i) ^ 2
      ∂((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) =
      5 / 2 := by
  have h1 := (oneSided_moments (hlin 1) one_ne_zero 0).2
  have h2 := (mirrored_moments (J := lin 1) (θ := 0) (g := g) (c := 1) (e := fun _ => 0)
    (fun y => by rw [hlin, add_zero]) (fun _ => rfl) one_ne_zero).2
  have h3 := (two_oneSided_vs_mirrored (hlin 1) one_ne_zero 0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, sum_g]; norm_num
  · rw [h2, sum_g]; norm_num
  · rw [h3, sum_g]; norm_num

-- With the value `3` at the centre, the mirrored pair beats two independent perturbations.
example :
    ∫ x, ∑ i, (oneSided (lin 3) 0 1 0 x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) =
      21 ∧
    ∫ x, ∑ i, (mirrored (lin 3) 0 1 x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) <
    ∫ p, ∑ i, ((oneSided (lin 3) 0 1 0 p.1 i + oneSided (lin 3) 0 1 0 p.2 i) / 2 - g i) ^ 2
      ∂((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
  have h1 := (oneSided_moments (hlin 3) one_ne_zero 0).2
  have h3 := (two_oneSided_vs_mirrored (hlin 3) one_ne_zero 0).2.1
  rw [sum_g] at h3
  refine ⟨by rw [h1, sum_g]; norm_num, h3.2 (by norm_num)⟩

-- An objective with the even term `x₁²`.
private def curved (y : Fin 2 → ℝ) : ℝ := 1 + y 0 + y 0 ^ 2

-- The even term disappears: the mirrored estimate is `⟨g, x⟩ x` and its error is `3`.
example (x : Fin 2 → ℝ) :
    mirrored curved 0 1 x = (fun i => x 0 * x i) ∧
    ∫ x, ∑ i, (mirrored curved 0 1 x i - g i) ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = 3 := by
  have hJ : ∀ y, curved (0 + y) = 1 + ∑ i, g i * y i + (fun y : Fin 2 → ℝ => y 0 ^ 2) y :=
    fun y => by simp [curved, g, Fin.sum_univ_two]
  have he : ∀ y : Fin 2 → ℝ, (fun y : Fin 2 → ℝ => y 0 ^ 2) (-y) = y 0 ^ 2 := fun y => by simp
  refine ⟨?_, ?_⟩
  · rw [(mirrored_spec curved 0 1 x).2 1 g _ hJ he one_ne_zero]
    funext i
    simp [g, Fin.sum_univ_two]
  · rw [(mirrored_moments hJ he one_ne_zero).2, sum_g]
    norm_num

-- A negative size `σ = -1` gives the same one-sided error.
example :
    ∫ x, ∑ i, (oneSided (lin 1) 0 (-1) 0 x i - g i) ^ 2
      ∂(Measure.pi fun _ => gaussianReal 0 1) = 5 := by
  rw [(oneSided_moments (hlin 1) (by norm_num : (-1 : ℝ) ≠ 0) 0).2, sum_g]
  norm_num

-- With the baseline equal to the value at the centre, two independent perturbations have half
-- the error of a mirrored pair: `3/2` against `3`.
example :
    ∫ p, ∑ i, ((oneSided (lin 1) 0 1 1 p.1 i + oneSided (lin 1) 0 1 1 p.2 i) / 2 - g i) ^ 2
      ∂((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) =
      3 / 2 := by
  rw [(two_oneSided_vs_mirrored (hlin 1) one_ne_zero 1).1, sum_g]
  norm_num

-- In dimension `0` both errors vanish.
example (J : (Fin 0 → ℝ) → ℝ) (θ : Fin 0 → ℝ) :
    ∫ x, ∑ i, (oneSided J θ 1 0 x i - (0 : Fin 0 → ℝ) i) ^ 2
      ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 ∧
    ∫ x, ∑ i, (mirrored J θ 1 x i - (0 : Fin 0 → ℝ) i) ^ 2
      ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 := by
  simp

end MathlibExt.Probability.MirroredPerturbationsTests
