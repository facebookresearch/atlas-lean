/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PairwiseFlatAtomBound
public meta import MathlibExt.Complexity.PairwiseFlatAtomBound

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
open FlatAtom
private def bits (p : Bool × Bool) (i : Fin 3) :=
  if i=0 then p.1 else if i=1 then p.2 else p.1 ^^ p.2
example (i j : Option (Fin 3)) : (∑ s : Bool × Bool, (1:ℚ)*sign bits i s*sign bits j s) =
    if i=j then ∑ _ : Bool × Bool, (1:ℚ) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,bits,sign]
example : (∑ s : Bool × Bool, if ∀ i, bits s i=false then (1:ℚ) else 0)=1 := by
  have h (s : Bool × Bool) : (∀ i, bits s i=false) ↔ s=(false,false) := by decide +revert
  simp [h]
