/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.PalindromeRuns

example : ([] : List Empty).runCode = [] := rfl

-- Returning to an earlier letter starts a new run; lengths have no fixed upper limit.
example : ([6, 6, 4, 6, 9, 9, 9] : List Nat).runCode = [(6, 2), (4, 1), (6, 1), (9, 3)] := by
  decide

example {α : Type*} [DecidableEq α] (w : List α) :
    w.runCode.flatMap (fun p => List.replicate p.2 p.1) = w :=
  ((List.runCode_eq_iff w w.runCode).mp rfl).2.2

example {α : Type*} [DecidableEq α] (a : α) : ([a, a]).runCode ≠ [(a, 1), (a, 1)] := by
  intro eq
  have h := ((List.runCode_eq_iff _ _).mp eq).2.1
  simp at h

-- The pinned nil/singleton equations and this specialization of the recursive step
-- implement contraction on the input word directly.
example {α : Type*} [DecidableEq α] (a b : α) (s : List α) :
    (a :: b :: s).destutter (· ≠ ·) =
      if a = b then (b :: s).destutter (· ≠ ·) else a :: (b :: s).destutter (· ≠ ·) := by
  by_cases h : a = b
  · subst b; simp [List.destutter_cons']
  · simp [List.destutter_cons', h]

example {α : Type*} [DecidableEq α] (w : List α) (h : w.Palindrome) :
    (w.runCode.map Prod.snd).reverse = w.runCode.map Prod.snd :=
  ((List.palindrome_iff_run_letters_lengths w).mp h).2.reverse_eq
