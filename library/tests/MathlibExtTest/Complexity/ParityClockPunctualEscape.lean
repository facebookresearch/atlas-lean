/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityClockPunctualEscape
import Mathlib.Tactic

-- On a tick a sign flips with probability 1/4. Compute the signed return
-- by propagating both bit masses; two conditionally independent signs have
-- the square of that signed return, NOT the square of its clock average.
example :
    let advance := fun (v : ℚ × ℚ) => ((3*v.1+v.2)/4,(v.1+3*v.2)/4)
    let ret := fun (k : ℕ) => let v := advance^[k] (1,0); v.1-v.2
    let read := fun (ws : List (ℕ × ℚ)) (d : ℕ) => (ws.map fun z => z.2*(ret z.1)^d).sum
    let a := [(1,1/12),(2,3/4),(3,1/6)]
    let b := [(1,1/15),(2,6/7),(5,8/105)]
    read a 1=1/4 ∧ read b 1=1/4 ∧ read a 2=9/128 ∧ read b 2=9/128 ∧
      (a.map fun z => z.2*(z.1:ℚ)).sum<(b.map fun z => z.2*(z.1:ℚ)).sum := by
  intro advance ret read a b
  norm_num [a,b,read,ret,advance,Function.iterate_succ_apply',List.sum_cons]
