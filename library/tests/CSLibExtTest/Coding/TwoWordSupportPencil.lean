/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TwoWordSupportPencil
public import Mathlib.Algebra.Field.ZMod

/-!
# Rounded equality can have a nonconstant profile

Puncture the ternary simplex at infinity and append a common zero coordinate. The three active
columns give a plane of distance two. The exceptional infinity word has weight three while all
others have weight two: the support inequality is sharp despite a nonzero total defect.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace TwoWordSupportPencilTest

open Cslib.CodingTheory Cslib.CodingTheory.TwoWordSupportPencil Finset

/-- **Punctured ternary simplex with a zero column.**
Consider the ternary rows $(0,1,2,0)$ and $(1,1,1,0)$. Their span has minimum distance two
and their support union has size three, attaining $2+\lceil 2/3\rceil$. The four directional
weights are $3,2,2,2$, so the excess over the minimum is one, not zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks only for a support lower bound. This punctured ternary
example with a zero column attains rounded equality at d=2 although its directional weights
3,2,2,2 are not constant. -/
theorem punctured :
    let u := (![0, 1, 2, 0] : Fin 4 → ZMod 3)
    let v := (![1, 1, 1, 0] : Fin 4 → ZMod 3)
    let C : LinearCode (ZMod 3) (Fin 4) := Submodule.span (ZMod 3) {u, v}
    C.minDist = 2 ∧ (active u v).card = 2 + (2 ⌈/⌉ (3 : ℕ)) ∧
      (∀ z, hammingNorm (word u v z) = if z = none then 3 else 2) ∧
      ∑ z, (hammingNorm (word u v z) - 2) = 1 := by
  intro u v C
  have hi : LinearIndependent (ZMod 3) ![u, v] := by
    apply linearIndependent_fin2.mpr
    dsimp only [u, v]; decide +kernel
  have hm : ∀ z, #((active u v).filter fun i ↦ missing u v i = z) ≤
      #((active u v).filter fun i ↦ missing u v i = some 0) := by dsimp only [u, v]; decide +kernel
  have h := plane_distance u v hi (some 0) hm
  have hd : (active u v).card - #((active u v).filter fun i ↦ missing u v i = some 0) = 2 := by
    dsimp only [u, v]; decide +kernel
  rw [hd] at h
  refine ⟨h, ?_⟩
  dsimp only [u, v]; decide +kernel

end TwoWordSupportPencilTest
