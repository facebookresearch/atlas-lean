/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.RectangularEvaluationCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory Cslib.CodingTheory.RectangularEvaluation Finset Module

namespace CSLibExtTest.Coding.RectangularEvaluationCode

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7

/-- **A four-by-six grid over the seven-element field.** Evaluate at $x=0,1,2,3$ and
$y=1,2,3,4,5,6$ with $X$-degree at most one and $Y$-degree strictly below three. The code
has length 24, dimension six and minimum distance twelve. The word from $X(Y-1)(Y-2)$ is
in the code and attains this distance: its support has three rows and four columns.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§14.4, Exercise 14.1(2)(a), p. 298; the exercise asks for length, dimension and distance of
bivariate evaluations on S₁×S₂ over F_q; the example here uses a 4×6 grid over F₇: dimension 6,
distance 12, attained by X(Y−1)(Y−2). -/
public theorem four_by_six :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let x (i : Fin 4) := (i.val : ZMod 7)
    let y (j : Fin 6) := (j.val : ZMod 7) + 1
    let C := (encode x y 1 3).range
    let w (z : Fin 4 × Fin 6) := x z.1 * ((y z.2 - 1) * (y z.2 - 2))
    Fintype.card (Fin 4 × Fin 6) = 24 ∧ finrank (ZMod 7) C = 6 ∧
      LinearCode.minDist C = 12 ∧ w ∈ C ∧ hammingNorm w = 12 := by
  intro _ x y C w
  have hx : Function.Injective x := by
    intro i j; exact (show ∀ i j, x i = x j → i = j by dsimp [x]; decide) i j
  have hy : Function.Injective y := by
    intro i j; exact (show ∀ i j, y i = y j → i = j by dsimp [y]; decide) i j
  have h := parameters hx hy (by decide : 1 < 4) (by decide : 0 < 3) (by decide : 3 ≤ 6)
  have hw := product_word hx hy (by decide : 1 < 4) (by decide : 0 < 3) (by decide : 3 ≤ 6)
    ({0} : Finset (Fin 4)) ({0,1} : Finset (Fin 6)) rfl (by decide)
  refine ⟨h.1, h.2.2.1, h.2.2.2, ?_, by dsimp [w, x, y]; decide +kernel⟩
  have he : (fun z : Fin 4 × Fin 6 ↦ (∏ i ∈ ({0} : Finset (Fin 4)), (x z.1 - x i)) *
      ∏ j ∈ ({0,1} : Finset (Fin 6)), (y z.2 - y j)) = w := by
    funext z
    have h01 : (0 : Fin 6) ∉ ({(1 : Fin 6)} : Finset (Fin 6)) := by decide
    simp only [prod_singleton, prod_insert h01, w,
      show x 0 = 0 by rfl, show y 0 = 1 by decide, show y 1 = 2 by decide, sub_zero]
  exact he ▸ hw.1

end CSLibExtTest.Coding.RectangularEvaluationCode
