/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.LexicographicPathOrderingTotal
import Mathlib.Tactic

/-! # Totality of the lexicographic path ordering on ground terms

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, Theorem 4.30, p. 120 (not read;
unverified). Ground terms built from constants are comparable under a total precedence, and two
distinct variables are not comparable, so the theorem needs its ground hypotheses. -/

open FirstOrder FirstOrder.Language MathlibExt.Logic.LexicographicPathOrderingWanted
namespace LexicographicPathOrderingTotalTest

variable {L : Language} {α : Type} [DecidableEq α] [Countable α] [Infinite α]
  [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
  [PartialOrder (Σ n, L.Functions n)]

-- Two constants are comparable under a total precedence.
example (htotal : ∀ a b : Σ n, L.Functions n, a < b ∨ b < a ∨ a = b) (c d : L.Functions 0) :
    (lexicographicPathOrdering L α).lpo (.func c ![]) (.func d ![]) ∨
      (lexicographicPathOrdering L α).lpo (.func d ![]) (.func c ![]) ∨
      (.func c ![] : L.Term α) = .func d ![] :=
  lexicographicPathOrdering_total_of_varFinset_eq_empty htotal (by simp [Term.varFinset])
    (by simp [Term.varFinset])

-- A unary application of a constant and another constant are comparable.
example (htotal : ∀ a b : Σ n, L.Functions n, a < b ∨ b < a ∨ a = b) (f : L.Functions 1)
    (c d : L.Functions 0) :
    (lexicographicPathOrdering L α).lpo (.func f (fun _ => .func c ![])) (.func d ![]) ∨
      (lexicographicPathOrdering L α).lpo (.func d ![]) (.func f (fun _ => .func c ![])) ∨
      (.func f (fun _ => .func c ![]) : L.Term α) = .func d ![] :=
  lexicographicPathOrdering_total_of_varFinset_eq_empty htotal (by simp [Term.varFinset])
    (by simp [Term.varFinset])

-- Between two distinct ground terms, one that is not above the other is below it.
example (htotal : ∀ a b : Σ n, L.Functions n, a < b ∨ b < a ∨ a = b) {s t : L.Term α}
    (hs : s.varFinset = ∅) (ht : t.varFinset = ∅) (hne : s ≠ t)
    (hst : ¬ (lexicographicPathOrdering L α).lpo s t) :
    (lexicographicPathOrdering L α).lpo t s := by
  rcases lexicographicPathOrdering_total_of_varFinset_eq_empty htotal hs ht with h | h | h
  · exact absurd h hst
  · exact h
  · exact absurd h hne

-- No term is below a variable, so two distinct variables are not comparable.
example {x y : α} (hxy : x ≠ y) :
    ¬ (lexicographicPathOrdering L α).lpo (.var x) (.var y) ∧
      ¬ (lexicographicPathOrdering L α).lpo (.var y) (.var x) ∧
      (.var x : L.Term α) ≠ .var y := by
  have below : ∀ u : α, ∀ t : L.Term α, ¬ (lexicographicPathOrdering L α).lpo (.var u) t := by
    intro u t h
    rcases ((lexicographicPathOrdering L α).spec _ _).1 h with
      ⟨z, rfl, hz, hne⟩ | ⟨m, n, f, sargs, g, targs, hs, -, -⟩
    · simp only [Term.varFinset, Finset.mem_singleton] at hz
      exact hne (hz ▸ rfl)
    · cases hs
  exact ⟨below x _, below y _, fun h => hxy (by cases h; rfl)⟩

end LexicographicPathOrderingTotalTest
