/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.ExistentialPositive

/-!
# Tests for existential-positive sentences

Over one binary relation, `∃ x y, E(x, y) ∧ x = y` is existential-positive, neither always true nor
always false on nonempty structures, and hence equivalent to a Boolean union of conjunctive queries.
The trivial sentences fall under the other two cases, and the empty structure has to be excluded.
-/

open FirstOrder FirstOrder.Language

namespace MathlibExtTest.ModelTheory.ExistentialPositive

private inductive Rel : ℕ → Type
  | edge : Rel 2

private def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

private instance instIsRelationalL : L.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The structure on `M` with edge relation `E`. -/
@[instance_reducible]
private def graph {M : Type} (E : M → M → Prop) : L.Structure M where
  funMap f _ := f.elim
  RelMap
    | Rel.edge, s => E (s 0) (s 1)

private def edge : L.Relations 2 := Rel.edge

/-- `∃ x y, E(x, y) ∧ x = y`. -/
private def loop : L.Sentence := ∃' ∃' (edge.boundedFormula₂ &0 &1 ⊓ &0 =' &1)

private theorem loop_isExistentialPositive : BoundedFormula.IsExistentialPositive loop :=
  .ex (.ex (.inf (.of_isAtomic (.rel _ _)) (.of_isAtomic (.equal _ _))))

private theorem realize_loop {M : Type} (E : M → M → Prop) :
    @Sentence.Realize L M (graph E) loop ↔ ∃ x, E x x := by
  let := graph E
  simp only [Sentence.Realize, Formula.Realize, loop, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual]
  constructor
  · rintro ⟨x, y, h, hxy⟩
    have hE : E x y := h
    have hxy' : x = y := hxy
    exact ⟨x, by rwa [← hxy'] at hE⟩
  · rintro ⟨x, h⟩
    exact ⟨x, x, h, rfl⟩

example : ∃ U : L.BooleanUCQ, ∀ (M : Type) [L.Structure M] [Nonempty M],
    M ⊨ loop ↔ U.Realize M := by
  rcases loop_isExistentialPositive.valid_or_unsatisfiable_or_exists_booleanUCQ with h | h | h
  · let := graph fun _ _ : Unit => False
    exact absurd ((realize_loop _).mp (h Unit)) (by simp)
  · let := graph fun _ _ : Unit => True
    exact absurd ((realize_loop _).mpr ⟨(), trivial⟩) (h Unit)
  · exact h

/-- The union `(∃ x, E(x, x)) ∨ ∃ x y, E(x, y) ∧ E(y, x)`. -/
private def union : L.BooleanUCQ where
  disjuncts := [ [⟨2, edge, ![0, 0]⟩], [⟨2, edge, ![0, 1]⟩, ⟨2, edge, ![1, 0]⟩] ]
  disjuncts_ne_nil := by simp
  atoms_ne_nil := by simp

private theorem realize_union {M : Type} (E : M → M → Prop) :
    @BooleanUCQ.Realize L union M (graph E) ↔ ∃ x y, E x y ∧ E y x := by
  let := graph E
  constructor
  · rintro ⟨q, hq, σ, hσ⟩
    simp only [union, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have h : E (σ 0) (σ 0) := hσ _ (List.mem_singleton_self _)
      exact ⟨_, _, h, h⟩
    · exact ⟨σ 0, σ 1, hσ ⟨2, edge, ![0, 1]⟩ (by simp), hσ ⟨2, edge, ![1, 0]⟩ (by simp)⟩
  · rintro ⟨x, y, hxy, hyx⟩
    refine ⟨[⟨2, edge, ![0, 1]⟩, ⟨2, edge, ![1, 0]⟩], by simp [union],
      fun k => if k = 0 then x else y, fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hxy
    · exact hyx

-- The two disjuncts are not alternatives for one assignment: a two-cycle without loops suffices.
example : @BooleanUCQ.Realize L union Bool (graph fun x y => x ≠ y) :=
  (realize_union _).mpr ⟨false, true, by decide, by decide⟩

example : ¬ @BooleanUCQ.Realize L union Bool (graph fun x y => x = false ∧ y = true) := by
  rw [realize_union]
  rintro ⟨x, y, ⟨hx, _⟩, _, hx'⟩
  exact absurd (hx.symm.trans hx') (by decide)

-- The trivial sentences are existential-positive.
example : BoundedFormula.IsExistentialPositive (⊤ : L.Sentence) := .top

example : BoundedFormula.IsExistentialPositive (⊥ : L.Sentence) := .bot

-- `∃ x, x = x` is true in every nonempty structure and false in the empty one.
example : BoundedFormula.IsExistentialPositive (∃' (&0 =' &0) : L.Sentence) ∧
    (∀ (M : Type) [L.Structure M] [Nonempty M], M ⊨ (∃' (&0 =' &0) : L.Sentence)) ∧
    ¬ @Sentence.Realize L Empty (graph fun _ _ => False) (∃' (&0 =' &0)) := by
  refine ⟨.ex (.of_isAtomic (.equal _ _)), fun M _ _ => ?_, ?_⟩
  · simp [Sentence.Realize, Formula.Realize]
  · simp [Sentence.Realize, Formula.Realize]

end MathlibExtTest.ModelTheory.ExistentialPositive
