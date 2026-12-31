/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.LeeYang.GraceWalshSzego
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The hypotheses of the open-disc coincidence theorem

A symmetric affine sum has a zero off the diagonal. Dropping either symmetry
or separate affinity permits a zero in the polydisc with no diagonal zero.
-/

open MvPolynomial MathlibExt.Combinatorics

namespace PhyslibExtTest.GraceWalshSzego

private lemma pair_in_disc (i : Fin 2) : ‖(if i = 0 then (1 : ℂ) else -1)‖ < 2 := by
  split <;> norm_num

-- Apply the result to the zero at (1, -1) of a symmetric linear polynomial.
example : ∃ x : ℂ, ‖x‖ < 2 ∧ x + x = 0 := by
  let Q : MvPolynomial (Fin 2) ℂ := ∑ i, X i
  have hsym : Q.IsSymmetric := by
    intro e
    simp only [Q, map_sum, rename_X]
    exact Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℂ))
  have haff : StatMech.LeeYang.IsMultiAffine fun z => eval z Q := by
    intro i z t
    fin_cases i <;> simp [Q, Fin.sum_univ_two]
    ring
  obtain ⟨x, hx, hz⟩ := grace_walsh_szego_disc 2 (by decide) 2 (by norm_num)
    Q hsym haff ⟨_, pair_in_disc, by simp [Q, Fin.sum_univ_two]⟩
  exact ⟨x, hx, by simpa [Q, Fin.sum_univ_two] using hz⟩

-- Affine in both variables, with no symmetry. Diagonal restriction gives -2.
example :
    let f := fun z : Fin 2 → ℂ => z 0 - z 1 - 2
    StatMech.LeeYang.IsMultiAffine f ∧
    (∃ w, (∀ i, ‖w i‖ < 2) ∧ f w = 0) ∧ ∀ x, f (fun _ => x) ≠ 0 := by
  dsimp only
  refine ⟨?_, ⟨_, pair_in_disc, ?_⟩, ?_⟩
  · intro i z t
    fin_cases i <;> simp <;> ring
  · norm_num
  · intro x
    norm_num

-- Symmetric, with a quadratic term in each variable. The diagonal value is -4.
example :
    let f := fun z : Fin 2 → ℂ => (z 0 - z 1) ^ 2 - 4
    (∀ z, f (z ∘ Equiv.swap 0 1) = f z) ∧
    (∃ w, (∀ i, ‖w i‖ < 2) ∧ f w = 0) ∧ ∀ x, f (fun _ => x) ≠ 0 := by
  dsimp only
  refine ⟨?_, ⟨_, pair_in_disc, ?_⟩, ?_⟩
  · intro z
    simp
    ring
  · norm_num
  · intro x
    norm_num

-- The boundary root of X - 1 is excluded from the open unit disc.
example : ¬∃ x : ℂ, ‖x‖ < 1 ∧ x - 1 = 0 := by
  rintro ⟨x, hx, h⟩
  rw [sub_eq_zero.mp h, norm_one] at hx
  exact lt_irrefl _ hx

end PhyslibExtTest.GraceWalshSzego
