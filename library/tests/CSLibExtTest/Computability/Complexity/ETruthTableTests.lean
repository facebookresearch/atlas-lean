/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.ETruthTable

/-!
# Tests for truth tables of functions in E

These examples check the order of truth-table entries and instantiate the polynomial-time bound
for truth tables at logarithmic lengths.
-/

namespace Cslib.Complexity.ETruthTable.Tests

open Cslib.Complexity.NisanWigderson

-- Entry i is the value on the binary digits of i, least significant first.
example : truthTable (fun x => x.headD false) 2 = [false, true, false, true] := by decide

example : truthTable (fun x => x.getD 1 false) 2 = [false, false, true, true] := by decide

-- The truth table at length zero has one entry, the value on the empty string.
example (f : List Bool → Bool) : truthTable f 0 = [f []] := by
  simp [truthTable, natBits]

-- With K = 1 and K₀ = 0, the input arity of the table is ⌊log₂ |x|⌋ + 1, so it has
-- 2 ^ (⌊log₂ |x|⌋ + 1) entries.
example {f : List Bool → Bool} (hf : f ∈ Cslib.Complexity.Classes.E) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun x : List Bool => truthTable f (Nat.log 2 x.length + 1)) := by
  simpa using isPolyTime_truthTable_of_mem_E hf 1 0

end Cslib.Complexity.ETruthTable.Tests
