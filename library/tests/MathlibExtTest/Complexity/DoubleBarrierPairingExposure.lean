/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DoubleBarrierPairingExposure
import Mathlib.Tactic

open Finset

-- A mask describes the two independent tosses in each of four pairs. Iterate
-- the actual stopped balance transitions with integer ticket counts. Once
-- stopped, all remaining tickets stay with that exit. Terminal pay is sampled
-- at the end, not credited to an exit at a later fictitious pair.
private def score (u v r k : ℕ) : ℤ :=
  let run := fun (x : ℤ × ℤ × ℤ) (i : Fin 4) =>
    let a : ℤ := if i.val<k then u else if i.val<4-k then u else v
    let b : ℤ := if i.val<k then u else if i.val<4-k then v else v
    let d : ℤ := u+v
    (d^2*x.1+x.2.2*a*b,d^2*x.2.1+x.2.2*(d-a)*(d-b),x.2.2*(a*(d-b)+(d-a)*b))
  let x := (List.finRange 4).foldl run (0,0,1)
  x.1-x.2.1+r*x.2.2

example : score 2 1 6 0<score 2 1 6 1 ∧ score 2 1 6 2<score 2 1 6 1 ∧
    score 3 1 4 1<score 3 1 4 2 ∧ score 3 1 5 1<score 3 1 5 0 := by decide
