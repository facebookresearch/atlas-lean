/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Positivity
import Mathlib.Tactic.NormNum

/-!
# Signs, fresh labels, and repeated projection

An entry supported on two patterns tests both the negative coefficient in
the centered even part and the sign of the odd part.
-/

namespace MathlibExt.NielsenLengths

private noncomputable def entry : Family Unit := fun i j k _ =>
  if k.isSome then 0 else if i = some false ∧ j = none then 7
  else if i = some true ∧ j = some true then 3 else 0

example : block entry .odd .even .fresh ((),()) = 17 := by
  norm_num [block, project, value, Part.terms, entry]

example (f : Family ℕ) (h : Form (triples f)) (x : ℕ) :
    0 ≤ block f .odd .odd .even (x,x) := by
  simpa using (h.block .odd .odd .even).pos [(1,x)]

example : overlap (3,true) (3,false) = some false ∧ overlap (3,true) (5,true) = none := by
  decide

end MathlibExt.NielsenLengths
