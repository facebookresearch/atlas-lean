/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GaussianHadamardMatrix

@[expose] public section

open ProbabilityTheory MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

-- A single coefficient c has one Gaussian coordinate and variance parameter c², not |c|.
example (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => c
    (Measure.pi fun _ : Fin (1 * 1) => gaussianReal 0 1).real
        {ω | x ≤ ‖C.hadamard (Matrix.of fun i j => ω (finProdFinEquiv (i, j)))‖} ≤
      2 * Real.exp (-x ^ 2 / (2 * c ^ 2)) := by
  intro C
  have he : Set.range (Sum.elim (fun i => ∑ j, C i j ^ 2) (fun j => ∑ i, C i j ^ 2)) =
      {c ^ 2} := by
    ext a
    constructor
    · rintro ⟨i | j, rfl⟩ <;> simp [C]
    · rintro rfl
      exact ⟨Sum.inl 0, by simp [C]⟩
  simpa only [he, csSup_singleton, Nat.cast_one, one_add_one_eq_two] using
    measureReal_norm_hadamard_gaussian_ge C hx
