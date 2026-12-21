/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ThreeProbeClauseCompilation

open LocalTestWanted Finset
open scoped BigOperators

open Cslib.Logic.LegacyPL

example (T : LocalTest ℕ Bool Bool (Fin 3))
    (hd : ∀ r, Function.Injective (fun i => T.query (r,i))) :
    ∃ φ : CNF, φ.length ≤ 16 ∧ ∀ v : ℕ → Bool,
      (φ.filter fun C => !(C.any fun t => v t.1 == t.2)).length =
        (univ.filter fun r => !(T.decision r (fun i => v (T.query (r,i))))).card := by
  obtain ⟨φ,size,_,sound⟩ := three_probe_clause_compilation T hd
  exact ⟨φ,by simpa using size,sound⟩
