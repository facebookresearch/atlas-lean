/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.DyckNonregular

/-! # Tests for nonregularity of the one-pair Dyck language -/

open Cslib.ChomskySchutzenbergerWanted

-- Concatenated pairs are balanced too: the language is not just the nested blocks.
example : [(0, true), (0, false), (0, true), (0, false)] ∈ dyckLanguage 1 :=
  IsDyckWord.append (IsDyckWord.wrap IsDyckWord.nil) (IsDyckWord.wrap IsDyckWord.nil)

-- Equal total counts do not rescue a premature close.
example : [(0, false), (0, true)] ∉ dyckLanguage 1 := by
  have first_open {w : List (Fin 1 × Bool)} (h : IsDyckWord w) :
      w.head?.map Prod.snd ≠ some false := by
    induction h with
    | nil => decide
    | @append u v _ _ hu hv => cases u <;> simp_all
    | wrap => simp
  intro h
  exact first_open h rfl

-- The computable Boolean matcher of any proposed expression disagrees on some input.
example (r : RegularExpression (Fin 1 × Bool)) :
    ∃ w, ¬ (r.rmatch w = true ↔ w ∈ dyckLanguage 1) := by
  by_contra! h
  apply not_exists_regex_dyckLanguage_one
  exact ⟨r, Set.ext fun w => (r.rmatch_iff_matches' w).symm.trans (h w)⟩
