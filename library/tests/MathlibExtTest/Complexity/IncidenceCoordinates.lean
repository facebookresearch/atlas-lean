/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.IncidenceCoordinates
public meta import MathlibExt.Complexity.IncidenceCoordinates

open IncidenceCoordinates
private def names : Fin 2 → Fin 2 → Nat := fun i j => if i = 0 then 9 else if j = 0 then 4 else 9
#guard (active names).card == 2
#guard (compact names 1 1).1 == (compact names 0 0).1
#guard (compact names 1 0).1 == 4
#guard (active (fun (_ : Fin 2) (j : Fin 0) => j.elim0 : Fin 2 → Fin 0 → Nat)).card == 0
example : (active names).card ≤ 2*2 := (preserves names (fun _ _ => true) false).1
