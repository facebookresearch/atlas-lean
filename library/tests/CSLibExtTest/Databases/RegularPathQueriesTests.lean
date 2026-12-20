/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.RegularPathQueries
import Mathlib.Computability.RegularExpressions

/-!
# Tests for containment of regular path queries

* A two-edge path spells `ab`.
* The empty path: `(x, x)` answers every language containing the empty word.
* In the path graph of `ab`, the only word from the first to the last node is `ab`.
* A word of `L₁` outside `L₂` refutes containment.
* The theorem applies to languages of regular expressions.
-/

namespace Cslib.Databases.RegularPathQueriesTests

open Cslib.Databases.RegularPathQueries

/-- The edges `0 →a 1 →b 2` spell `ab`. -/
example : Reach ({(0, 'a', 1), (1, 'b', 2)} : Finset (ℕ × Char × ℕ)) 0 ['a', 'b'] 2 :=
  .cons (y := 1) (by simp) (.cons (y := 2) (by simp) (.nil 2))

/-- Empty paths are allowed: on any graph, `(x, x)` answers a language with the empty word. -/
example (E : Finset (ℕ × Char × ℕ)) (L : Language Char) (h : [] ∈ L) (x : ℕ) :
    (x, x) ∈ answers L E :=
  mem_answers.2 ⟨[], h, .nil x⟩

/-- In the path graph of `ab`, every path from `0` to `2` spells `ab`. -/
example (v : List Char) (h : Reach (pathFrom 0 ['a', 'b']) 0 v 2) : v = ['a', 'b'] := by
  simpa using eq_drop_of_reach_pathFrom h le_rfl (by simp)

/-- A word of `L₁` that is not in `L₂` refutes containment. -/
example (L₁ L₂ : Language Char) (h₁ : ['a'] ∈ L₁) (h₂ : ['a'] ∉ L₂) : ¬ Contained L₁ L₂ :=
  fun hc => h₂ (contained_iff_le.1 hc h₁)

/-- Regular path queries: containment of the path queries of two regular expressions. -/
example (r s : RegularExpression Char) :
    Contained r.matches' s.matches' ↔ r.matches' ≤ s.matches' :=
  contained_iff_le

end Cslib.Databases.RegularPathQueriesTests
