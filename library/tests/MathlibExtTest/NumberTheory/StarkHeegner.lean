/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StarkHeegner
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Concrete applications of the Stark–Heegner classification

Apply the two directions to $\mathbb Q(i)$ and $\mathbb Q(\sqrt{-5})$. The quadratic-algebra
generators supply the required square roots, without any assumed values of class numbers.
-/

namespace MathlibExtTest.StarkHeegner

open MetaMathlibExt QuadraticAlgebra NumberField

private instance negOneNonSquare : Fact (¬IsSquare (-1 : ℚ)) := ⟨not_isSquare_of_neg (by decide)⟩

private instance negFiveNonSquare : Fact (¬IsSquare (-5 : ℚ)) := ⟨not_isSquare_of_neg (by decide)⟩

private instance quadraticNumberField (a : ℚ) [Fact (¬IsSquare a)] :
    NumberField (QuadraticAlgebra ℚ a 0) := NumberField.of_module_finite ℚ _

private theorem gaussian_class_one : classNumber (QuadraticAlgebra ℚ (-1) 0) = 1 := by
  apply (stark_heegner_theorem 1 (by decide) squarefree_one (QuadraticAlgebra ℚ (-1) 0)
    (finrank_eq_two (-1 : ℚ) 0) ⟨ω, by simp [omega_pow_two_eq_add]⟩).mpr
  decide

private theorem sqrt_neg_five_class_not_one : classNumber (QuadraticAlgebra ℚ (-5) 0) ≠ 1 := by
  intro hc
  have hm := (stark_heegner_theorem 5 (by decide) Nat.prime_five.squarefree
    (QuadraticAlgebra ℚ (-5) 0) (finrank_eq_two (-5 : ℚ) 0)
    ⟨ω, by simp [omega_pow_two_eq_add]⟩).mp hc
  exact (by decide : 5 ∉ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) hm

end MathlibExtTest.StarkHeegner
