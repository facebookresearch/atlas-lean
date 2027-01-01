/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.StrongTwoConsistency

/-!
# Tests for arc consistency from strong 2-consistency

For two variables, one arc that allows equal values and full domains `{0, 1}`, the problem is
strongly 2-consistent, checked by `decide`, so its arc is consistent; and the two counterexamples
are neither 2-consistent nor strongly 2-consistent. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Algorithms.Lean.ArcConsistency

namespace CSLibExtTest.Algorithms.Lean.CSP.StrongTwoConsistency

/-- One arc $(0, 1)$ that allows equal values. -/
def equalArc : BinaryCSP (Fin 2) (Fin 2) where
  arcs := [(0, 1)]
  allowed _ _ a b := decide (a = b)

/-- The problem is strongly 2-consistent, so its arc is consistent. -/
example : ∀ e ∈ equalArc.arcs, ArcConsistent equalArc (fun _ => Finset.univ) e := by
  refine arcConsistent_of_stronglyKConsistent_two ?_ ?_
  · intro x a _ _
    simp [equalArc]
  · decide

/-- Neither counterexample is strongly 2-consistent. -/
example : (∃ (P : BinaryCSP (Fin 2) (Fin 2)) (dom : Fin 2 → Finset (Fin 2)), Symmetric P ∧
      (∀ e ∈ P.arcs, ArcConsistent P dom e) ∧ ¬ StronglyKConsistent P dom 2) ∧
    ∃ (P : BinaryCSP (Fin 2) (Fin 2)) (dom : Fin 2 → Finset (Fin 2)),
      (∀ e ∈ P.arcs, e.swap ∈ P.arcs) ∧ (∀ e ∈ P.arcs, ArcConsistent P dom e) ∧
      ¬ StronglyKConsistent P dom 2 := by
  obtain ⟨P, dom, -, -, -, -, -, hsym, -, hac, -, hS⟩ :=
    exists_symmetric_arcConsistent_not_kConsistent_two
  obtain ⟨Q, dom', -, -, -, -, -, hrev, -, -, hac', -, hS'⟩ :=
    exists_asymmetric_arcConsistent_not_kConsistent_two
  exact ⟨⟨P, dom, hsym, hac, hS⟩, Q, dom', hrev, hac', hS'⟩

end CSLibExtTest.Algorithms.Lean.CSP.StrongTwoConsistency
