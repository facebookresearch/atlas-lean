/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.LengthGaps

/-! # Alphabets, exponents and endpoints in sparse length languages -/

open Cslib.Language

example : ¬ Language.IsContextFree {w : List Bool | ∃ k : ℕ, w.length = 2 ^ k} :=
  not_isContextFree_length_powers (by decide)

example : ¬ Language.IsContextFree {w : List Unit | ∃ k : ℕ, w.length = 3 ^ k} :=
  not_isContextFree_length_powers (by decide)

example : ([true] : List Bool) ∈ ({w : List Bool | ∃ k : ℕ, w.length = 7 ^ k} : Language Bool) :=
  ⟨0, rfl⟩

-- Powers include exponent zero, but no power of two is zero.
example : ([] : List Bool) ∉ ({w : List Bool | ∃ k : ℕ, w.length = 2 ^ k} : Language Bool) := by
  rintro ⟨k, hk⟩
  change 0 = 2 ^ k at hk
  have := k.lt_two_pow_self
  omega

-- With no letters there are no qualifying words: the nonempty-alphabet assumption matters.
example : ({w : List Empty | ∃ k : ℕ, w.length = 2 ^ k} : Language Empty) = ∅ := by
  ext w
  have hw : w = [] := by cases w with | nil => rfl | cons x _ => exact x.elim
  subst w
  change (∃ k : ℕ, (0 : ℕ) = 2 ^ k) ↔ False
  rw [iff_false]
  rintro ⟨k, hk⟩
  have := k.lt_two_pow_self
  omega
