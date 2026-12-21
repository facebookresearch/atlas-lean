/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

/-! # Tests for the reduction to SIMPLE ASSEMBLY LINE BALANCING -/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec simpleAssemblyLineBalancingDec :=
  satDec_polyManyOneRed_simpleAssemblyLineBalancing

-- A truncated first frame is rejected.
example : simpleAssemblyLineBalancingDec (fromBinPacking [true]) = false := rfl

-- Inserting an empty arc list preserves a noncanonical item payload and the entire suffix.
example : fromBinPacking (delimit (delimit [false]) ++ [false, true]) =
    delimit (delimit [false]) ++ (delimit [] ++ [false, true]) := by
  simp [fromBinPacking, Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit]

-- No stations are needed for an empty line, but even a zero-time task needs a station.
example : SimpleAssemblyLineBalancingFeasible ([], [], 0, 0) :=
  ⟨Fin.elim0, fun a => a.elim0, fun k => k.elim0⟩

example : ¬ SimpleAssemblyLineBalancingFeasible ([0], [], 0, 0) := by
  rintro ⟨f, -⟩
  exact (f 0).elim0

-- A loop violates well-formedness regardless of the available capacity.
example : ¬ WellFormed ([1], [(0, 0)], 1, 1) :=
  fun h => h.2 0 (.single (by simp))

#print axioms satDec_polyManyOneRed_simpleAssemblyLineBalancing

end MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
