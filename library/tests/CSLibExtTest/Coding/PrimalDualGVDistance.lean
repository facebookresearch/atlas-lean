/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PrimalDualGVDistance
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Simultaneous primal and dual distance tests

In the length-six ternary space, each radius-one ball contains twelve nonzero words. For a
random three-dimensional subspace both incidence probabilities are $26/728$. The sum of the
two bad-event bounds is $6/7$, leaving positive probability that both distances are at least two.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace PrimalDualGVDistanceTest

open Cslib.CodingTheory Cslib.CodingTheory.PrimalDualGVDistance Module Finset

/-- **Ternary simultaneous distance two.**
There exists a three-dimensional linear code of length six over the three-element field such
that neither it nor its coordinate-dot-product dual contains a word of weight one.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88 (diagnostic parameters). -/
theorem ternary_pair : ∃ C : LinearCode (ZMod 3) (Fin 6), finrank (ZMod 3) C = 3 ∧
    2 ≤ C.minDist ∧ 2 ≤ C.dual.minDist :=
  exists_code (ZMod 3) (k := 3) (d := 2) (e := 2) (by decide) (by decide) (by decide)
    (by decide) (by rw [ZMod.card]; decide)

open scoped Classical in
example : (#{C ∈ grass (ZMod 3) 6 3 | C.minDist < 2 ∨ C.dual.minDist < 2} : ℝ) /
    (grass (ZMod 3) 6 3).card ≤ 6 / 7 := by
  refine (failure_bound (ZMod 3) (n := 6) (k := 3) (d := 2) (e := 2)
    (by decide) (by decide) (by decide) (by decide)).trans_eq ?_
  rw [ZMod.card, show volume 3 6 2 = 13 by decide]
  norm_num

-- For binary length three, a fixed nonzero vector appears in 1/7 of the lines but in 3/7 of
-- their dual planes. This distinguishes primal rank k from dual rank n-k.
open scoped Classical in
example (v : Fin 3 → ZMod 2) (hv : v ≠ 0) :
    ((#{C ∈ grass (ZMod 2) 3 1 | v ∈ C} : ℝ) / (grass (ZMod 2) 3 1).card = 1 / 7) ∧
    ((#{C ∈ grass (ZMod 2) 3 2 | v ∈ C} : ℝ) / (grass (ZMod 2) 3 2).card = 3 / 7) := by
  rw [membership_probability _ (by decide : 1 ≤ 3) (by decide) v hv,
    membership_probability _ (by decide : 2 ≤ 3) (by decide) v hv]
  norm_num

end PrimalDualGVDistanceTest
