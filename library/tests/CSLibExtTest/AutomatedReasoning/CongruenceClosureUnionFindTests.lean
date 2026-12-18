/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.CongruenceClosureUnionFind

/-!
# Tests for congruence closure by union-find

For the equations `c₀ = c₁`, `app(c₀, c₂) = c₃` and `app(c₁, c₂) = c₄`, the tests read off
`congruenceClosure_unionFind_correct`: one more congruence sweep leaves the induced
equivalence relation unchanged, it puts `c₃` and `c₄` in one class (by congruence from
`c₀ = c₁`), and it keeps `c₂` and `c₃` apart (an interpretation satisfying the equations
separates them).
-/

set_option autoImplicit false

open MetaMathlibExt Cslib.CongruenceClosureWanted

namespace CSLibExtTest.AutomatedReasoning.CongruenceClosureUnionFind

attribute [local instance] Classical.propDecidable

private abbrev c (n : ℕ) : GTerm := .const n

/-- The equations `c₀ = c₁`, `app(c₀, c₂) = c₃` and `app(c₁, c₂) = c₄`. -/
private noncomputable def eqs : Finset (GTerm × GTerm) :=
  {(c 0, c 1), (GTerm.app (c 0) (c 2), c 3), (GTerm.app (c 1) (c 2), c 4)}

private theorem mem_eqs {s t : GTerm} (h : (s, t) ∈ eqs) :
    CongClosure (fun u v => (u, v) ∈ eqs) s t := .hyp h

private theorem mem_closure {s : GTerm}
    (h : s = c 0 ∨ s = c 1 ∨ s = c 2 ∨ s = c 3 ∨ s = c 4) : s ∈ subtermClosure eqs := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [subtermClosure, subterms, eqs]

/-- One more congruence sweep merges no classes. -/
example (a b : ℕ) :
    Batteries.UnionFind.Equiv (congrStep eqs (congruenceClosureUF eqs)) a b ↔
      Batteries.UnionFind.Equiv (congruenceClosureUF eqs) a b :=
  (congruenceClosure_unionFind_correct eqs).1 a b

/-- `c₃` and `c₄` end in the same class. -/
example : Batteries.UnionFind.Equiv (congruenceClosureUF eqs)
    (termIndex eqs (c 3)) (termIndex eqs (c 4)) := by
  refine ((congruenceClosure_unionFind_correct eqs).2.1 _ _ (mem_closure (by simp))
    (mem_closure (by simp))).mpr ?_
  have h₁ : CongClosure (fun u v => (u, v) ∈ eqs) (c 3) (GTerm.app (c 0) (c 2)) :=
    .symm (mem_eqs (by simp [eqs]))
  have h₂ : CongClosure (fun u v => (u, v) ∈ eqs) (GTerm.app (c 0) (c 2))
      (GTerm.app (c 1) (c 2)) := .congr (mem_eqs (by simp [eqs])) (.refl _)
  have h₃ : CongClosure (fun u v => (u, v) ∈ eqs) (GTerm.app (c 1) (c 2)) (c 4) :=
    mem_eqs (by simp [eqs])
  exact h₁.trans (h₂.trans h₃)

/-- `c₂` and `c₃` end in different classes. -/
example : ¬ Batteries.UnionFind.Equiv (congruenceClosureUF eqs)
    (termIndex eqs (c 2)) (termIndex eqs (c 3)) := by
  rw [(congruenceClosure_unionFind_correct eqs).2.2 _ _ (mem_closure (by simp))
    (mem_closure (by simp))]
  intro h
  have := h ℕ (fun n => if n = 2 then 1 else 0) (fun _ _ => 0) (by
    intro e he
    simp only [eqs, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [GTerm.eval])
  simp [GTerm.eval] at this

end CSLibExtTest.AutomatedReasoning.CongruenceClosureUnionFind
