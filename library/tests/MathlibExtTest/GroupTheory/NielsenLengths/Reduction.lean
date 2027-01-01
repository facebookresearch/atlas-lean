/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Reduction

/-!
# Signed double cosets of four-move products

The first comparison uses both left and right changes of basis. The second
also inverts the comparison product. Both hold after adjoining any number of
fixed letters.
-/

namespace MathlibExt.NielsenLengths

private def a : Fin 3 × Bool := (0, true)
private def b : Fin 3 × Bool := (1, true)
private def c : Fin 3 × Bool := (2, true)
private def A : Fin 3 × Bool := (0, false)
private def B : Fin 3 × Bool := (1, false)
private def C : Fin 3 × Bool := (2, false)

private def first := evaluate [(C, B), (B, A), (A, b), (c, B)]
private def second := evaluate [(C, B), (B, A), (A, b), (B, c)]

example : (first (FreeGroup.of 0)).toWord = [B] := by decide +kernel
example : (first (FreeGroup.of 2)).toWord = [b, c, B, A] := by decide +kernel

example {β : Type*} (e : Fin 3 ↪ β) : Double (extend e first) (extend e second) := by
  apply Double.extend_along
  apply double_of_matches (fun i => [C, B, A][i.val]'(by simp))
  · unfold Function.Injective
    decide +kernel
  · unfold matchesBasis
    decide +kernel

private def third := evaluate [(C, B), (a, C), (a, b), (A, c)]
private def fourth := evaluate [(B, C), (a, B), (A, c), (C, b)]

example {β : Type*} (e : Fin 3 ↪ β) : Double (extend e third) (extend e fourth⁻¹) := by
  apply Double.extend_along
  apply double_of_matches (fun i => [a, C, B][i.val]'(by simp))
  · unfold Function.Injective
    decide +kernel
  · unfold matchesBasis
    decide +kernel

example {β : Type*} (e : Fin 3 ↪ β) (j : β) (h : j ∉ Set.range e) :
    extend e first (FreeGroup.of j) = FreeGroup.of j :=
  extend_out e first h

example {β : Type*} [DecidableEq β] (e : Fin 3 ↪ β) :
    extend e first = evaluate ([(C, B), (B, A), (A, b), (c, B)].map fun (x, y) =>
      ((e x.1, x.2), (e y.1, y.2))) :=
  extend_evaluate e _

end MathlibExt.NielsenLengths
