/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonTwoSampleSquare
import Mathlib.Tactic

open Real InformationTheory

-- At rates two and one, the true squared separation is one but the squared-error
-- risk is thirty. This is a calculation with the two actual Poisson count masses.
example : let P := fun (r : ℝ) (n : ℕ) => exp (-r)*r^n/n.factorial
    let E := fun (f : ℕ → ℕ → ℝ) => ∑' x : ℕ,P 2 x*(∑' y : ℕ,P 1 y*f x y)
    let F := fun x y : ℕ => ((x:ℝ)-y)^2-x-y
    E F=1 ∧ E (fun x y => (F x y-1)^2)=30 := by
  intro P E F
  have h := poisson_two_sample_square 2 1 (by norm_num) (by norm_num)
  have a := h.1; have b := h.2.1
  have t : ((2:ℝ)-1)^2=1 := by norm_num
  rw [t] at a b; exact ⟨a,by convert b using 1; norm_num⟩
