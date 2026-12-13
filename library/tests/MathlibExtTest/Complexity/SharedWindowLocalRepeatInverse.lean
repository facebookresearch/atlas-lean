/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedWindowLocalRepeatInverse
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count actual cyclic positions in a shared window or on the whole
-- deck. Averaging independent cuts makes each point uniform. Two
-- different deck sizes agree in both pair bins, but not in triples.
example :
    let pairs := fun (n k d : ℕ) => ∑ i ∈ range k,∑ j ∈ range k,if (i+d)%n=j then 1 else 0
    let trip := fun k : ℕ => ∑ i ∈ range k,∑ j ∈ range k,∑ l ∈ range k,
      if i=j ∧ j=l then 1 else 0
    let two := fun n k r d => r*pairs n k d*n^2+(37-r)*pairs n n d*k^2
    let three := fun n k r => r*trip k*n^3+(37-r)*trip n*k^3
    two 6 1 1 0*(7*3)^2=two 7 3 9 0*6^2 ∧ two 6 1 1 1*(7*3)^2=two 7 3 9 1*6^2 ∧
      three 6 1 1*(7*3)^3≠three 7 3 9*6^3 := by decide
