/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MinimaxEvenFaultShells
import Mathlib.Tactic

open Finset

-- Ordered signs from an urn with a positive and b negative entries.
-- The recurrence counts real ordered draws at integer populations;
-- using real variables below verifies the polynomial simplification.
private def orderedSign : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k+1, a, b => a*orderedSign k (a-1) b-b*orderedSign k a (b-1)

example (a b : ℝ) : orderedSign 2 a b=(a-b)^2-(a+b) ∧
    orderedSign 4 a b=(a-b)^4-(6*(a+b)-8)*(a-b)^2+3*(a+b)*(a+b-2) := by
  constructor <;> norm_num [orderedSign] <;> ring

-- For eight sites, fix a probe of size j and enumerate all fault sets
-- of each possible size. In the winning mix, choose size three with
-- four tickets and size two with one. Flip an independent fair coin to decide whether
-- to complement the probe. This preserves both even-fault counts and makes singleton
-- detection exactly fair.
example :
    let detect := fun (j k : ℕ) => ((Finset.range 256).filter fun w =>
      ((List.range 8).filter w.testBit).length=k ∧ ((List.range j).filter w.testBit).length%2=1).card
    let score := fun j => min (5*detect j 2) (2*detect j 4)
    let mix := min (5*(4*detect 3 2+detect 2 2)) (2*(4*detect 3 4+detect 2 4))
    (∀ j : Fin 5,5*score j.val<mix) ∧ 5*(4*detect 3 2+detect 2 2)=2*(4*detect 3 4+detect 2 4) := by
  intro detect score mix; constructor
  · intro j; fin_cases j <;> decide
  · decide
