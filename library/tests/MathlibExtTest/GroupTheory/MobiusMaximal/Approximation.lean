/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Approximation

open Filter MobiusMaximal

/-- Finite samples in the real chart can control all points of the circle at once. -/
example : ∃ (s : Finset ℝ) (δ : ℝ), 0 < δ ∧
    ∀ g : Circle ≃ₜ Circle, g 1 = 1 → StrictMono (line g) →
      (∀ x ∈ s, |line g x - x| < δ) → ∀ z, dist z (g z) < 1 := by
  have he : line (Homeomorph.refl Circle) = id := funext fun x => coord_point x
  simpa only [he, id_eq, Homeomorph.refl_apply] using uniform_tests
    (B := Homeomorph.refl Circle) rfl (he.symm ▸ strictMono_id) zero_lt_one

/-- A sufficiently late approximant has uniformly close inverse values. -/
example {f : ℕ → Circle ≃ₜ Circle} {g : Circle ≃ₜ Circle}
    (h : TendstoUniformly (fun n => ⇑(f n)) ⇑g atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ z, dist (g.symm z) ((f n).symm z) < ε :=
  (Metric.tendstoUniformly_iff.mp (uniform_symm h) ε hε).exists
