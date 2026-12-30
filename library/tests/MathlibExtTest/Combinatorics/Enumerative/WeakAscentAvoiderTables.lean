/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderTables

/-!
# Tests for the tables of Wilf classes of weak ascent sequences

The tables represent 335 closures, of which 334 lie in the 228 classes and one is not compared. The
closure is computed for concrete sets of patterns, and closing twice changes nothing.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderTables

open List MetaMathlibExt WeakAscentProfile weakAscent_wilf_classes_quadruples

example : classes.length = 228 ∧ representatives.length = 335 ∧ representatives.Nodup := by
  decide +kernel

example : (recurrences.map fun c => c.2.length).sum + others.length + pairs.length + 1 = 335 := by
  decide +kernel

example : closure (forbid [11, 21]) = forbid [11, 21, 101, 110, 201, 210] ∧
    closure (forbid [0, 1]) = forbid [0, 1, 100, 101, 102, 201] ∧
      closure (forbid [100, 101, 110, 201]) = forbid [100, 101, 110, 201] := by
  decide

example : ∀ l ∈ sublistsLen 4 codes, closure (closure (forbid l)) = closure (forbid l) := by
  decide +kernel

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderTables
