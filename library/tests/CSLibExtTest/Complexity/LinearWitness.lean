/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.LinearWitness
meta import CSLibExt.Complexity.LinearWitness

/-! # Denominator clearing, signed bit fields, degeneracies and an affine line without a vertex -/
open Cslib.Complexity.LinearWitness
-- x/2 ≤ -1/3 and -3x/4 ≤ 1/2 force x = -2/3.
private def fractional : Cslib.Complexity.IntegralWitness.System 2 1 := fun i k => match k with
  | none => if i = 0 then -1/3 else 1/2
  | some _ => if i = 0 then 1/2 else -3/4
#guard coefficient fractional 0 (some 0) == 3
#guard coefficient fractional 0 none == -2
#guard coefficient fractional 1 (some 0) == -6
#guard check fractional 3 (fun _ => -2)
#guard !(check fractional 1 (fun _ => -1))
#guard !(check fractional 3 (fun _ => 2))
#guard !(check fractional (-3) (fun _ => 2))
#guard !(check fractional 0 (fun _ => 0))
#guard verify fractional 2 [true,true,true,false,true]
#guard !(verify fractional 2 [true,true,false,false,true])
#guard !(verify fractional 2 [true,true,true,false])
#guard !(verify fractional 2 [true,true,true,false,true,false])
private def lineSystem : Cslib.Complexity.IntegralWitness.System 2 2 := fun i k => match k with
  | none => if i = 0 then 1/2 else -1/2
  | some j => if i = j then 1 else -1
#guard check lineSystem 2 (fun j => if j = 0 then 3 else 2)
#guard !(check lineSystem 2 (fun _ => 2))
-- Width 2: denominator 2 = [false,true], then (sign, magnitude) for numerators
-- z₀ = 3 and z₁ = 2, so (x₀, x₁) = (3/2, 1).
#guard verify lineSystem 2 [false,true, false,true,true, false,false,true]
-- The coordinate-swapped word encodes (2, 3)/2, which violates x₀ - x₁ = 1/2.
#guard !(verify lineSystem 2 [false,true, false,false,true, false,true,true])
-- A correctly sized word with zero denominator is rejected.
#guard !(verify fractional 2 [false,false, true,true,true])
-- x ≤ 1: the zero numerator is accepted with either sign bit (`true` negates the magnitude).
private def upperOne : Cslib.Complexity.IntegralWitness.System 1 1 := fun _ _ => 1
#guard verify upperOne 1 [true, false,false]
#guard verify upperOne 1 [true, true,false]
#guard verify upperOne 2 [true,false, true,true,false]
#guard !(check (m := 1) (n := 0) (fun _ _ => -1) 1 Fin.elim0)
#guard verify (m := 0) (n := 0) (fun i => Fin.elim0 i) 1 [true]
