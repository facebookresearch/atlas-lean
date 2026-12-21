/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.ModelTheory.Satisfiability

/-!
# Theory solvers for DPLL(T)

A Boolean literal uses the same index and polarity as a CSLib CNF literal. The index names an
atom, interpreted by a first-order sentence; the semantics also works when indices name more
general sentences. Consistency means the background theory and every signed sentence in the
input have a common nonempty model. The solver interface is stateless: it specifies the answers
and their certificates, not an incremental implementation or a decision algorithm for arbitrary
theories. Conflict completeness does not require exhaustive theory propagation.

## References

- Robert Nieuwenhuis, Albert Oliveras and Cesare Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*, J. ACM 53(6), 2006,
  937–977, §§3.3 and 4.1 (conflict clauses, theory propagation and explanations).
  https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.DPLLT

open FirstOrder Cslib.Logic.LegacyPL

universe u v

variable {L : Language.{u, v}}

/-- **Signed theory literal.** An index with positive polarity denotes its atom's sentence;
negative polarity denotes the negation of that sentence. -/
def literalSentence (atoms : Nat → L.Sentence) (lit : Nat × Bool) : L.Sentence :=
  if lit.2 then atoms lit.1 else (atoms lit.1).not

/-- **Theory with a literal assignment.** Add the sentences denoted by all input literals to the
background theory. This theory is satisfiable exactly when the input is consistent modulo the
background theory. -/
def theoryWithLiterals (T : L.Theory) (atoms : Nat → L.Sentence)
    (input : Finset (Nat × Bool)) : L.Theory :=
  T ∪ literalSentence atoms '' (input : Set (Nat × Bool))

/-- **Adding literals extends the theory.** Every sentence of the theory with the smaller input
is also in the theory with the larger input. -/
theorem theoryWithLiterals_mono (T : L.Theory) (atoms : Nat → L.Sentence)
    {small large : Finset (Nat × Bool)} (h : small ⊆ large) :
    theoryWithLiterals T atoms small ⊆ theoryWithLiterals T atoms large := by
  intro φ hφ
  rcases hφ with hφ | ⟨lit, hlit, rfl⟩
  · exact Or.inl hφ
  · exact Or.inr ⟨lit, h hlit, rfl⟩

/-- **A theory-consistent input is propositionally consistent.** A model gives truth values to
the atoms that satisfy the CNF of singleton clauses, one for every input literal. -/
theorem cnfSat_of_theoryConsistent (T : L.Theory) (atoms : Nat → L.Sentence)
    (input : Finset (Nat × Bool)) (h : (theoryWithLiterals T atoms input).IsSatisfiable) :
    CNFSat (input.toList.map fun lit ↦ [lit]) := by
  classical
  obtain ⟨N⟩ := h
  let value : Nat → Bool := fun i ↦ if N ⊨ atoms i then true else false
  refine cnfSat_iff_exists_satisfies.mpr ⟨value, ?_⟩
  intro clause hclause
  obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hclause
  have hmem : lit ∈ input := Finset.mem_toList.mp hlit
  have hsat : N ⊨ literalSentence atoms lit :=
    Language.Theory.realize_sentence_of_mem (theoryWithLiterals T atoms input)
      (Or.inr ⟨lit, hmem, rfl⟩)
  refine ⟨lit, List.mem_singleton_self lit, ?_⟩
  obtain ⟨i, bit⟩ := lit
  cases bit with
  | false =>
    have hn : ¬ (N ⊨ atoms i) := by simpa [literalSentence] using hsat
    simp [CNFLiteral.Satisfies, value, hn]
  | true =>
    have hp : N ⊨ atoms i := by simpa [literalSentence] using hsat
    simp [CNFLiteral.Satisfies, value, hp]

/-- **Answer of a theory consistency check.** The solver reports consistency or supplies a
finite set of literals as a conflict explanation. -/
inductive TheoryCheckResult where
  /-- The solver reports no conflict. -/
  | consistent
  /-- The solver reports an inconsistent explanation. -/
  | conflict (explanation : Finset (Nat × Bool))
  deriving DecidableEq

/-- **Theory solver for DPLL(T).** A solver checks a finite set of signed atom indices for
consistency in a theory, and can optionally suggest a new literal with an explanation. The
semantic obligations on these outputs are stated separately as `TheorySolver.Sound` and
`TheorySolver.Complete`. -/
structure TheorySolver where
  /-- Check the input or report a conflict explanation. -/
  check : Finset (Nat × Bool) → TheoryCheckResult
  /-- Either suggest a literal with an explanation or make no propagation. -/
  propagate : Finset (Nat × Bool) → Option ((Nat × Bool) × Finset (Nat × Bool)) := fun _ ↦ none

namespace TheorySolver

variable (solver : TheorySolver) (T : L.Theory) (atoms : Nat → L.Sentence)

/-- **Sound theory solver.** Each conflict explanation is an inconsistent subset of the input.
Each propagated literal is absent from the input and entailed by the theory with its explanation,
which must be a subset of the input. -/
structure Sound : Prop where
  /-- The conflict explanation is a subset of the input and not jointly satisfiable with `T`. -/
  conflict : ∀ {input expl}, solver.check input = .conflict expl →
    expl ⊆ input ∧ ¬ (theoryWithLiterals T atoms expl).IsSatisfiable
  /-- The explanation is a subset of the input and entails the fresh literal modulo `T`. -/
  propagation : ∀ {input lit expl}, solver.propagate input = some (lit, expl) →
    lit ∉ input ∧ expl ⊆ input ∧ (theoryWithLiterals T atoms expl ⊨ᵇ literalSentence atoms lit)

/-- **Conflict completeness of a theory solver.** Every theory-inconsistent input produces a
conflict answer. The solver need not propagate every entailed literal. -/
def Complete : Prop :=
  ∀ input, ¬ (theoryWithLiterals T atoms input).IsSatisfiable →
    ∃ expl, solver.check input = .conflict expl

/-- **Sound and complete consistency checking.** For a sound and conflict-complete solver,
the consistent answer is returned if and only if the background theory and input have a model. -/
theorem check_eq_consistent_iff (sound : solver.Sound T atoms)
    (complete : solver.Complete T atoms) (input : Finset (Nat × Bool)) :
    solver.check input = .consistent ↔ (theoryWithLiterals T atoms input).IsSatisfiable := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨expl, he⟩ := complete input hn
    rw [h] at he
    cases he
  · intro h
    cases hc : solver.check input with
    | consistent => rfl
    | conflict expl =>
      obtain ⟨hin, hn⟩ := sound.conflict hc
      exact False.elim (hn (h.mono (theoryWithLiterals_mono T atoms hin)))

/-- **A propagated literal follows from the current input.** For a sound solver every suggested
literal is entailed by the background theory and the full input, because its explanation is
contained in that input. -/
theorem entails_of_propagate (sound : solver.Sound T atoms) {input lit expl}
    (hp : solver.propagate input = some (lit, expl)) :
    theoryWithLiterals T atoms input ⊨ᵇ literalSentence atoms lit := by
  obtain ⟨_, hin, he⟩ := sound.propagation hp
  rw [Language.Theory.models_iff_not_satisfiable] at he ⊢
  intro h
  exact he (h.mono (Set.union_subset_union (theoryWithLiterals_mono T atoms hin) (by rfl)))

end TheorySolver

end Cslib.Algorithms.SAT.DPLLT
