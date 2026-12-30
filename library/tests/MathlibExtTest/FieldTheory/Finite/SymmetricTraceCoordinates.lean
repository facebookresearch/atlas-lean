/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.SymmetricTraceCoordinates
import Mathlib.Algebra.CharP.Two

namespace FiniteField.SymmetricTraceTests

open Module

variable {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L] [FiniteDimensional K L]

-- In degree one there is just the diagonal trace term.
example (hd : finrank K L = 1) (S : LinearMap.BilinForm K L) (hS : S.IsSymm) :
    ∃! a : L, ∀ x y : L, S x y = Algebra.trace K L (a * x * y) := by
  obtain ⟨g, hg, hu⟩ := (isSymm_iff_existsUnique_trace_coordinates K L (r := 0) hd S).mp hS
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hg hu
  refine ⟨g 0, hg, fun a ha => ?_⟩
  exact congrFun (hu (fun _ => a) ha) 0

-- In a cubic binary extension only the g₀ term contributes to the diagonal.
example [CharP L 2] (hq : Nat.card K = 2) (hd : finrank K L = 3)
    (S : LinearMap.BilinForm K L) (hS : S.IsSymm) :
    ∃ a b : L, (∀ x y : L, S x y = Algebra.trace K L (a * x * y) +
      Algebra.trace K L (b * (x * y ^ 2 + x ^ 2 * y))) ∧
      ∀ x : L, S x x = Algebra.trace K L (a * x ^ 2) := by
  obtain ⟨g, hg, _⟩ := (isSymm_iff_existsUnique_trace_coordinates K L (r := 1) hd S).mp hS
  refine ⟨g 0, g 1, ?_, ?_⟩
  · intro x y; simpa [hq, Fin.sum_univ_one] using hg x y
  · intro x
    simpa [hq, Fin.sum_univ_one, pow_two, mul_assoc, CharTwo.add_self_eq_zero] using hg x x

end FiniteField.SymmetricTraceTests
