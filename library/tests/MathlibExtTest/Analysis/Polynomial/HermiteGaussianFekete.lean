/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.HermiteGaussianFekete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HermiteGaussianFeketeTest
open Polynomial Finset Real

-- The two-point optimizer is (−1,1) in the probabilists' scaling, with value 4/e.
example (t : ℝ) (ht : 0 < t) :
    4 * t ^ 2 * exp (-(t ^ 2)) ≤ 4 * exp (-1) ∧
      (4 * t ^ 2 * exp (-(t ^ 2)) = 4 * exp (-1) ↔ t = 1) := by
  obtain ⟨h, hm, ph, best⟩ := hermite_gaussian_fekete 2 (by decide)
  have eq : (hermite 2).map (Int.castRingHom ℝ) = X ^ 2 - 1 := by
    rw [show 2 = 1 + 1 by decide, hermite_succ, hermite_one]; simp [sq]
  rw [eq, Fin.prod_univ_two] at ph
  have a := congrArg (eval (-1)) ph; have b := congrArg (eval 1) ph
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_pow] at a b
  norm_num at a b
  have order := hm (by decide : (0 : Fin 2) < 1)
  have pair : h 0 = -1 ∧ h 1 = 1 := by
    rcases a with a | a <;> rcases b with b | b <;>
      constructor <;> linarith
  let x : Fin 2 → ℝ := ![-t, t]
  have mx : StrictMono x := by
    intro i j lt; fin_cases i <;> fin_cases j <;> norm_num [x] at *; linarith
  have ⟨le, iff⟩ := best x mx
  let F (v : Fin 2 → ℝ) := exp (-(∑ i, v i ^ 2) / 2) *
    ∏ i, ∏ j, if i < j then (v j - v i) ^ 2 else 1
  change F x ≤ F h at le; change F x = F h ↔ x = h at iff
  have f (v : Fin 2 → ℝ) : F v = exp (-(v 0 ^ 2 + v 1 ^ 2) / 2) * (v 1 - v 0) ^ 2 := by
    norm_num [F, Fin.sum_univ_two, Fin.prod_univ_two]
  have fx : F x = 4 * t ^ 2 * exp (-(t ^ 2)) := by rw [f]; dsimp [x]; ring_nf
  have fh : F h = 4 * exp (-1) := by rw [f, pair.1, pair.2]; norm_num; ring
  have xh : x = h ↔ t = 1 := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have hi := congrFun e 1; change t = h 1 at hi; exact hi.trans pair.2
    · subst t; funext i; fin_cases i <;> simp [x, pair.1, pair.2]
  simpa only [fx, fh, xh] using And.intro le iff

-- The degree-three factorization is into three distinct real roots of X³−3X.
example : ∃ h : Fin 3 → ℝ, StrictMono h ∧ ∏ i, (X - C (h i)) = X ^ 3 - 3 * X := by
  obtain ⟨h, hm, ph, _⟩ := hermite_gaussian_fekete 3 (by decide)
  refine ⟨h, hm, ph.trans ?_⟩
  norm_num [hermite_succ, hermite_zero, derivative_mul]; ring

end HermiteGaussianFeketeTest
