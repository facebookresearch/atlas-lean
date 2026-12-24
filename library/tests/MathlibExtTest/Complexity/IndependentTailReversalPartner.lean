/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentTailReversalPartner
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count ordered score pairs and the actual occasional reversal.
-- Compare both within-tail tables by cross products. Changing the
-- reversal probability separates the two genuine ticket laws.
example :
    let bins := fun (p : Fin 3 → ℕ) (keep k : ℕ) => ∑ i : Fin 3,∑ j : Fin 3,p i*p j*
      ((if i.val+j.val=k then keep else 0)+(if 4-(i.val+j.val)=k then 5-keep else 0))
    let a := bins ![9,13,4]; let b := bins ![44,65,11]
    a 3 0*b 3 1=b 3 0*a 3 1 ∧ a 3 4*b 3 3=b 3 4*a 3 3 ∧
      a 4 0*b 4 1≠b 4 0*a 4 1 := by decide
