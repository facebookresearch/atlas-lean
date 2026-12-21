/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.BirthDeathInnovation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for the equilibrium of the birth, death and innovation model

With two classes, birth rate `λ 1 = 1`, death rates `δ 1 = δ 2 = 2` and innovation rate `ν = 2`,
the equilibrium is `f_eq = (1, 1/2)`, and the system matrix `[[-3, 2], [1, -2]]` has the
eigenvector `(1, 1)` for the eigenvalue `-1`, so `f(t) = (1 + e^{-t}, 1/2 + e^{-t})` is a
solution; it converges to `f_eq`. For the simple BDIM on two classes with `b = 2`, `d = 1`
(`θ = 2`), the frequencies are `p = (1/2, 1/2)`, the power law `(1/2) i ^ 0` of exponent `0`, so
the exact power-law clause needs three classes. The balanced simple BDIM on three classes has
`p 1 = 1 / (1 + 1/2 + 1/3) = 6/11`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Real Domains.Biology.PopulationGenetics.BirthDeathInnovation
open scoped Topology

namespace DomainsTest.Biology.PopulationGenetics.BirthDeathInnovation

/-- The equilibrium `f_eq 1 = ν / δ 1 = 1` for `λ = 1`, `δ = 2`, `ν = 2`. -/
example : bdimEquilibrium (fun _ => 1) (fun _ => 2) 2 1 = 1 := by
  norm_num [bdimEquilibrium]

/-- The equilibrium `f_eq 2 = (ν / δ 2) (λ 1 / δ 1) = 1/2` for `λ = 1`, `δ = 2`, `ν = 2`. -/
example : bdimEquilibrium (fun _ => 1) (fun _ => 2) 2 2 = 1 / 2 := by
  norm_num [bdimEquilibrium]

-- The explicit solution `(1 + e^{-t}, 1/2 + e^{-t})` on two classes.
private noncomputable def testSolution (t : ℝ) (i : ℕ) : ℝ :=
  bdimEquilibrium (fun _ => 1) (fun _ => 2) 2 i + exp (-t)

private theorem testSolution_isSolution :
    IsSolution 2 (fun _ => 1) (fun _ => 2) 2 testSolution := by
  intro t _ i hi
  refine ((((hasDerivAt_neg t).exp).const_add
    (bdimEquilibrium (fun _ => 1) (fun _ => 2) 2 i)).hasDerivWithinAt).congr_deriv ?_
  have hi' : i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl <;> norm_num [bdimField, testSolution, bdimEquilibrium] <;> ring

/-- The explicit solution converges to the equilibrium `1` in class `1`. -/
example : Tendsto (fun t => testSolution t 1) atTop (𝓝 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hconv, -, -⟩ :=
    (bdim_equilibrium_spec (N := 2) le_rfl (ν := 2) two_pos).1 (fun _ => 1) (fun _ => 2)
      (fun _ _ => one_pos) (fun _ _ => two_pos)
  have h := hconv testSolution testSolution_isSolution 1 (by simp)
  have h1 : bdimEquilibrium (fun _ => 1) (fun _ => 2) 2 1 = 1 := by norm_num [bdimEquilibrium]
  rwa [h1] at h

/-- On two classes, the simple BDIM with `b = 2`, `d = 1` has the frequencies `(1/2, 1/2)`, a
power law of exponent `0`, although `b ≠ d`. -/
example : (∃ C : ℝ, ∀ i ∈ Icc 1 2,
      bdimEquilibrium (fun j : ℕ => 2 * j) (fun j : ℕ => 1 * j) 1 i /
          ∑ j ∈ Icc 1 2, bdimEquilibrium (fun j : ℕ => 2 * j) (fun j : ℕ => 1 * j) 1 j =
        C * (i : ℝ) ^ (-(0 : ℝ))) ∧ (2 : ℝ) ≠ 1 := by
  obtain ⟨-, hp, -, -, -⟩ := (bdim_equilibrium_spec (N := 2) le_rfl (ν := 1) one_pos).2 2 1
    two_pos one_pos
  beta_reduce at hp
  refine ⟨⟨1 / 2, fun i hi => ?_⟩, by norm_num⟩
  rw [hp i hi]
  have hi' : i = 1 ∨ i = 2 := by simp at hi; omega
  rcases hi' with rfl | rfl <;>
    norm_num [sum_Icc_succ_top]

/-- The balanced simple BDIM on three classes has `p 1 = 6/11`. -/
example : bdimEquilibrium (fun j : ℕ => 1 * j) (fun j : ℕ => 1 * j) 1 1 /
    ∑ j ∈ Icc 1 3, bdimEquilibrium (fun j : ℕ => 1 * j) (fun j : ℕ => 1 * j) 1 j = 6 / 11 := by
  obtain ⟨-, -, hbal, -, -⟩ := (bdim_equilibrium_spec (N := 3) (by norm_num) (ν := 1) one_pos).2 1 1
    one_pos one_pos
  beta_reduce at hbal
  rw [hbal rfl 1 (by simp)]
  norm_num [sum_Icc_succ_top]

end DomainsTest.Biology.PopulationGenetics.BirthDeathInnovation
