/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.NoisyIntervalParityQueryCuts
public meta import CSLibExt.Computability.Machines.NoisyIntervalParityQueryCuts

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
open ParityCut
example : report (fun i : Fin 3 => i=2) 0 2=true := rfl
example : report (fun _ : Fin 3 => false) 0 2=false := rfl
private def query (_ : Fin 3) : Bool × Bool := (false,true)
example : ∀ x y : Bool → Bool,x false=false → y false=false → ∀ z : Fin 3 → Bool,
    (Finset.univ.filter (fun i => report x (query i).1 (query i).2≠z i)).card≤1 →
    (Finset.univ.filter (fun i => report y (query i).1 (query i).2≠z i)).card≤1 →
    report x false true=report y false true := by
  apply (robust false false true query Finset.univ 1).2; decide
