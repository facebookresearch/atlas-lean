/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianDirectionalDerivative
import Mathlib.Tactic.NormNum

/-!
# Tests for nonnegative directional derivatives
-/

open MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

-- The linear-to-constant case: differentiate a single variable with weight one.
example : (⟨1, isHomogeneous_one _ _⟩ : H 1 0) ∈ L 1 0 := by
  refine mem_L_directional_derivative (fun _ => 1) (fun _ => zero_le_one)
    ⟨X 0, isHomogeneous_X ℝ 0⟩ ⟨Or.inr ?_, ?_⟩ _ ?_
  · intro z; simpa using (z 0).ne_zero
  · intro m; simp [coeff_X]; split <;> simp
  · simp

-- A boundary direction with two active coordinates, in the cubic-to-quadratic case.
example (f : H 3 3) (hf : f ∈ L 3 3) :
    (⟨pderiv 0 f.1 + pderiv 1 f.1, f.2.pderiv.add f.2.pderiv⟩ : H 3 2) ∈ L 3 2 := by
  refine mem_L_directional_derivative (fun i => if i = 2 then 0 else 1) ?_ f hf _ ?_
  · intro i; split <;> simp
  · simp [Fin.sum_univ_succ]

-- Unequal weights in the recursive case.
example (f : H 2 4) (hf : f ∈ L 2 4) :
    (⟨pderiv 0 f.1 + (2 : ℝ) • pderiv 1 f.1,
      f.2.pderiv.add ((homogeneousSubmodule _ ℝ 3).smul_mem _ f.2.pderiv)⟩ : H 2 3) ∈ L 2 3 := by
  refine mem_L_directional_derivative (fun i => if i = 0 then 1 else 2) ?_ f hf _ ?_
  · intro i; split <;> norm_num
  · simp [Fin.sum_univ_two]

-- The direction may vanish identically, even when there are no variables.
example {n d : ℕ} (f : H n (d + 1)) (hf : f ∈ L n (d + 1)) :
    (⟨0, (homogeneousSubmodule _ ℝ d).zero_mem⟩ : H n d) ∈ L n d := by
  exact mem_L_directional_derivative (fun _ => 0) (fun _ => le_rfl) f hf _ (by simp)
