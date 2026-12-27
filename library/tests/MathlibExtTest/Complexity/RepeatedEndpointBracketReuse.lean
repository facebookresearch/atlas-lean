/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepeatedEndpointBracketReuse
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Two points on a two-site line: select the left singleton, the
-- full interval, or the right singleton. The two actual interval
-- mixtures have the same nonuniform marginal and all four ordered
-- pair bins. The
-- repeated-endpoint contrast separates the choices of reuse.
example :
    let draw := fun (I : Fin 3) (b : Bool) => if I=1 then (1/2:ℚ) else
      if (I=2)=b then 1 else 0
    let m := fun (b : Bool) => if b then (1/4:ℚ) else 3/4
    let pairs := fun (w : Fin 3 → ℚ) r i j => r*(∑ I,w I*draw I i*draw I j)+(1-r)*m i*m j
    let triples := fun (w : Fin 3 → ℚ) r i j k => r*(∑ I,w I*draw I i*draw I j*draw I k)+
      (1-r)*m i*m j*m k
    let a : Fin 3 → ℚ := ![5/8,1/4,1/8]; let b : Fin 3 → ℚ := ![13/24,5/12,1/24]
    (∀ i j,pairs a (1/2) i j=pairs b (3/4) i j) ∧
      triples a (1/2) false false true-triples a (1/2) false true true≠
      triples b (3/4) false false true-triples b (3/4) false true true := by
  intro draw m pairs triples a b; constructor
  · intro i j; cases i <;> cases j <;> norm_num [pairs,draw,m,a,b,Fin.sum_univ_succ]
  · norm_num [triples,draw,m,a,b,Fin.sum_univ_succ]
