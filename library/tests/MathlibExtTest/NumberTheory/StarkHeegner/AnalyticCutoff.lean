/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StarkHeegner
import MathlibExt.NumberTheory.StarkHeegner.ActualTwists
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A prime beyond the sieve and the twist at conductor 33

The prime $1000003\equiv19\pmod{24}$ exceeds the range of the finite sieve. The second check uses
$h(-163)=1$ to obtain the conductor $33$ estimate with the actual class number at $-5379$.
-/

namespace MathlibExtTest.StarkHeegner

open MetaMathlibExt MetaMathlibExt.StarkHeegner QuadraticAlgebra NumberField Real

private instance largeNonSquare : Fact (¬IsSquare (-1000003 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

private instance largeNumberField : NumberField (QuadraticAlgebra ℚ (-1000003) 0) :=
  NumberField.of_module_finite ℚ _

private theorem prime_beyond_sieve : classNumber (QuadraticAlgebra ℚ (-1000003) 0) ≠ 1 := by
  intro h
  have hs := (show Nat.Prime 1000003 by norm_num1).squarefree
  have hm := (stark_heegner_theorem 1000003 (by norm_num) hs (QuadraticAlgebra ℚ (-1000003) 0)
    (finrank_eq_two (-1000003 : ℚ) 0) ⟨ω, by simp [omega_pow_two_eq_add]⟩).mp h
  exact (by decide : 1000003 ∉ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) hm

private theorem conductor_33_error : let r := exp (-π * sqrt 163 / 33)
    |gaussClassNumber (-5379) * log (23 + 4 * sqrt 33) - (80 / 33) * π * sqrt 163| ≤
      66 * r / (1 - r) ^ 2 := by
  exact (actual_twisted_estimates (p := 163) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel)).2.2.2

end MathlibExtTest.StarkHeegner
