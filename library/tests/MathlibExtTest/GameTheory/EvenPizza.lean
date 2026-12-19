/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EvenPizza
import Mathlib.Tactic

/-!
**A rotated, nonuniform pizza.** With six slice weights $1,2,3,4,5,6$ in cyclic order,
opening at index five gives Alice weight twelve, regardless of Bob's choices. A policy
which changes ends shows both a wrap through index zero and an actual change of direction.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), pp. 2–3, Theorem 2 for even lengths; this cutting and play are tested here.
-/

namespace MathlibExtTest.GameTheory.EvenPizza

open MathlibExt.GameTheory.EvenPizza

private def weight (i : Fin 6) : ℝ := i.val + 1
private def switchEnds (hist : List (Fin 6)) : Bool := hist.length == 1

example : follow switchEnds 2 6 [5] = [4, 3, 0, 1, 2] := by decide

example (bob : List (Fin 6) → Bool) :
    Legal (5 :: follow bob 2 6 [5]) ∧ Shifts (follow bob 2 6 [5]) ∧
      weight 5 + ((replies (follow bob 2 6 [5])).map weight).sum = 12 := by
  obtain ⟨legal, shifts, score⟩ := opening_forces_parity 2 5 bob weight
  refine ⟨legal, shifts, score.trans ?_⟩
  norm_num [Fin.sum_univ_succ, weight, Fin.val_succ]

-- Equal cuts bound even unrestricted play, not just the policy demonstrated above.
example {f : Fin 8} {tail : List (Fin 8)} (h : Legal (f :: tail)) :
    1 + ((replies tail).map (fun _ => (1 : ℝ))).sum = 4 := by
  convert equal_slices_half 3 h using 1
  norm_num

end MathlibExtTest.GameTheory.EvenPizza
