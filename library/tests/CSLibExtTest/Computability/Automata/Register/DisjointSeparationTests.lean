/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.DisjointSeparation

namespace Cslib.Automata.Register.DisjointSeparationTests

open Cslib.Automata.Register
open Cslib.Automata.Register.DisjointSeparation

/-! ### Both colors, an unseen query, and an atom that changes color -/

-- `red 1, blue 2, query 1`: the last occurrence of `1` is red.
example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] ∈
    (lastColorLang .red : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] ∉
    (lastColorLang .blue : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- `red 1, blue 2, query 2`: the last occurrence of `2` is blue.
example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 2)] ∈
    (lastColorLang .blue : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 2)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 2)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- `red 1, blue 2, query 3`: the queried atom never occurred, so the word is in neither language.
example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 3)] ∉
    (lastColorLang .red : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 3)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 3)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 3)] ∉
    (lastColorLang .blue : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 3)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 3)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- The atom `1` occurs red and then blue: only its last (blue) occurrence counts.
example : [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] ∈
    (lastColorLang .blue : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] =
      [(Label.red, 1), (.blue, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] ∉
    (lastColorLang .red : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] =
      [(Label.red, 1), (.blue, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- Reversed order: blue then red, so the word is red.
example : [(Label.blue, (1 : ℕ)), (.red, 1), (.query, 1)] ∈
    (lastColorLang .red : Language (Label × ℕ)) := by
  rw [show [(Label.blue, (1 : ℕ)), (.red, 1), (.query, 1)] =
      [(Label.blue, 1), (.red, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- A query letter inside the prefix is not allowed.
example : [(Label.red, (1 : ℕ)), (.query, 1), (.query, 1)] ∉
    (lastColorLang .red : Language (Label × ℕ)) := by
  rw [show [(Label.red, (1 : ℕ)), (.query, 1), (.query, 1)] =
      [(Label.red, 1), (.query, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

-- The two languages are disjoint.
example (w : List (Label × ℕ)) (h : w ∈ (lastColorLang .red : Language (Label × ℕ))) :
    w ∉ (lastColorLang .blue : Language (Label × ℕ)) :=
  disjoint_lastColorLang h

/-! ### The one-register automata -/

example : [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] ∈
    (lastColorNRA (eqStructure ℕ) .red).language := by
  rw [lastColorNRA_language (by decide),
    show [(Label.red, (1 : ℕ)), (.blue, 2), (.query, 1)] =
      [(Label.red, 1), (.blue, 2)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] ∉
    (lastColorNRA (eqStructure ℕ) .red).language := by
  rw [lastColorNRA_language (by decide),
    show [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] =
      [(Label.red, 1), (.blue, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] ∈
    (lastColorNRA (eqStructure ℕ) .blue).language := by
  rw [lastColorNRA_language (by decide),
    show [(Label.red, (1 : ℕ)), (.blue, 1), (.query, 1)] =
      [(Label.red, 1), (.blue, 1)] ++ [(.query, 1)] from rfl,
    append_query_mem_lastColorLang_iff, ← lastLabel_eq_some_iff]
  decide

example : IsOneNRARecognizable (eqStructure ℕ) (lastColorLang .red : Language (Label × ℕ)) :=
  isOneNRARecognizable_lastColorLang (by decide)

/-! ### No deterministic separator -/

example : ¬∃ L : Language (Label × ℕ), IsDRARecognizable (eqStructure ℕ) L ∧
    (∀ w ∈ (lastColorLang .red : Language (Label × ℕ)), w ∈ L) ∧
    (∀ w ∈ (lastColorLang .blue : Language (Label × ℕ)), w ∉ L) :=
  not_exists_dra_separator

example : ¬IsDRARecognizable (eqStructure ℕ) (lastColorLang .red : Language (Label × ℕ)) :=
  not_isDRARecognizable_lastColorLang_red

end Cslib.Automata.Register.DisjointSeparationTests
