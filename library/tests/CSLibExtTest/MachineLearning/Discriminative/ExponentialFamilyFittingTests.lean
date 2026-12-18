/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Discriminative.ExponentialFamilyFitting

/-! # Fitting a ternary categorical model and families with redundant or empty statistics -/

open Finset Cslib.MachineLearning.ExponentialFamily

-- The three indicator features are redundant (they sum to one), yet every positive law
-- on three labels is fitted exactly, not merely up to a single average.
example (p : Fin 3 → ℝ) (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) :
    ∃ g : Fin 3 → ℝ, density 1 (fun x i => if i = x then 1 else 0) g = p := by
  let f (x i : Fin 3) : ℝ := if i = x then 1 else 0
  obtain ⟨g, hg⟩ := exists_density_fit f p hp hs
  refine ⟨g, funext fun i => ?_⟩
  simpa only [mean_apply_eq_dotProduct, dotProduct, f, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq] using (hg i).symm

-- With no statistics the Gibbs law is uniform on labels; the entropy bound includes data
-- on the boundary of the simplex.
example (p : Fin 3 → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (∑ x, Real.negMulLog (p x)) ≤ 3 * Real.negMulLog (1 / 3) := by
  let f : Fin 3 → Fin 0 → ℝ := fun _ _ => 0
  have h := (density_maxEntropy f 0 p hp hs (fun i => Fin.elim0 i)).1
  simpa [density_one_eq_softmax, Real.softmax, dotProduct] using h

-- Shifting a constant statistic changes the parameter but not the density.
example : density (X := Fin 3) 1 (fun _ (_ : Unit) => (1 : ℝ)) (fun _ => 7) =
    density 1 (fun _ (_ : Unit) => (1 : ℝ)) (fun _ => 0) := by
  funext x
  simpa [density_one_eq_softmax, dotProduct] using
    Real.softmax_add_const (fun _ : Fin 3 => (0 : ℝ)) 7 x
