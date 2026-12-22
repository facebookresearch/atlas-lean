/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CollisionCountMoments
import Mathlib.Probability.Distributions.Bernoulli

/-! # Unequal biased samples: collision counts with nonzero mixed covariance -/

open MeasureTheory ProbabilityTheory Finset

private noncomputable def p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def q : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
private noncomputable abbrev coin (r : unitInterval) := bernoulliMeasure false true r

private abbrev hist {n : ℕ} (x : Fin n → Bool) (a : Bool) := #{i | x i = a}
private abbrev selfCount (x : Fin 3 → Bool) : ℝ := ∑ a, ((hist x a).choose 2 : ℝ)
private abbrev crossCount (z : (Fin 3 → Bool) × (Fin 2 → Bool)) : ℝ :=
  ∑ a, (hist z.1 a : ℝ) * hist z.2 a

-- Both shared-index corrections matter: the sampling laws, as well as the sample sizes, differ.
example :
    let X := Measure.pi (fun _ : Fin 3 ↦ coin p)
    let Y := Measure.pi (fun _ : Fin 2 ↦ coin q)
    (∫ x, selfCount x ∂X) = 15 / 8 ∧ Var[selfCount; X] = 63 / 64 ∧
    (∫ z, crossCount z ∂X.prod Y) = 5 / 2 ∧ (∫ z, crossCount z ^ 2 ∂X.prod Y) = 17 / 2 ∧
    (∫ z, selfCount z.1 * crossCount z ∂X.prod Y) = 69 / 16 := by
  intro X Y
  have hf (r : unitInterval) : (coin r).real {false} = r :=
    bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton _) (by simp) (by simp)
  have ht (r : unitInterval) : (coin r).real {true} = 1 - (r : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem r (measurableSet_singleton _) (by simp) (by simp)
  have h := collision_count_moments (coin p) (coin q) 3 2
  dsimp only at h
  have hc : Nat.choose 3 2 = 3 := by decide
  norm_num only [Fintype.sum_bool, hf, ht, p, q, hc, Nat.cast_ofNat] at h
  have e : selfCount = fun x ↦ ((hist x true).choose 2 : ℝ) + (hist x false).choose 2 := by
    funext x; exact Fintype.sum_bool _
  simpa only [X, Y, e, crossCount, hist, Fintype.sum_bool, p, q] using h

-- An independent enumeration of the raw position pairs, without histograms or moment formulas.
-- Each integer weight is 576 times the probability of that outcome.
example :
    let C := fun x : Fin 3 → Bool ↦ #{ij : Fin 3 × Fin 3 | ij.1 < ij.2 ∧ x ij.1 = x ij.2}
    let D := fun (x : Fin 3 → Bool) (y : Fin 2 → Bool) ↦ #{ij : Fin 3 × Fin 2 | x ij.1 = y ij.2}
    let w := fun (x : Fin 3 → Bool) (y : Fin 2 → Bool) ↦
      (∏ i, if x i then 3 else 1) * (∏ j, if y j then 1 else 2)
    (∑ x, ∑ y, w x y * C x * D x y) = 2484 ∧ (∑ x, ∑ y, w x y * (D x y)^2) = 4896 := by
  decide
