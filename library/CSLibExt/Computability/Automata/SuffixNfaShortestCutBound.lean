/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # The cut states on a shortest accepted NFA word -/

@[expose] public section
namespace NfaCuts

/-- **Guess the beginning of the final ten using a three-state NFA.**
State zero keeps scanning and may guess a true bit. The guess moves to state one; only
false can then reach state two. State two has no outgoing transitions, so a successful
guess must begin the two-letter suffix rather than an arbitrary occurrence.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercise 2.2(1), p. 82; §2.4, Definition 2.4.2, p. 40,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This answers the
first specified-state construction in the exercise. -/
def ten : NFA Bool (Fin 3) :=
  ⟨fun p a => {q | (p=0 ∧ q=0) ∨ (p=0 ∧ a=true ∧ q=1) ∨ (p=1 ∧ a=false ∧ q=2)},{0},{2}⟩

/-- **All cuts of a shortest accepted word need distinct states.**
For any NFA without ε-transitions, with any finite type of states and any sets of start and
accept states, take an accepted word of minimum length.
For each cut choose a state reachable on the prefix from which the suffix can reach an
accepting state. If two cuts shared that state one could skip the intervening letters and
accept a shorter word. Thus the number of states exceeds the minimum accepted length.
The argument allows multiple initial and final states and assumes no determinism.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercise 2.24, p. 88; proof of Theorem 2.9.1, pp. 69–70; §2.4, Definition 2.4.2,
p. 40, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book states
this bound for DFAs (Exercise 2.24); the pigeonhole argument in the proof of Theorem 2.9.1,
applied to an accepting sequence of states as in Definition 2.4.2, gives it for NFAs. -/
theorem lower {A S : Type*} [Fintype S] (M : NFA A S) (w : List A) (accept : w ∈ M.accepts)
    (short : ∀ v ∈ M.accepts, w.length ≤ v.length) : w.length+1 ≤ Fintype.card S := by
  classical
  have cut (i : Fin (w.length+1)) : ∃ q ∈ M.evalFrom M.start (w.take i),
      w.drop i ∈ M.acceptsFrom {q} := by
    have a : w.take i++w.drop i ∈ M.acceptsFrom M.start := by
      rw [List.take_append_drop]; exact M.mem_acceptsFrom.mpr (M.mem_accepts.mp accept)
    obtain ⟨r,hr,reach⟩ := (M.mem_acceptsFrom).1 (M.append_mem_acceptsFrom.mp a)
    obtain ⟨q,hq,tail⟩ := M.mem_evalFrom_iff_exists.mp reach
    exact ⟨q,hq,M.mem_acceptsFrom.mpr ⟨r,hr,tail⟩⟩
  let state (i : Fin (w.length+1)) := (cut i).choose
  have diff (i j : Fin (w.length+1)) (lt : i<j) : state i ≠ state j := by
    intro eq; obtain ⟨_,tail⟩ := (cut j).choose_spec
    obtain ⟨r,hr,h⟩ := M.mem_acceptsFrom.mp tail
    have takeMem : state j ∈ M.evalFrom M.start (w.take i) := eq ▸ (cut i).choose_spec.1
    have a : w.take i++w.drop j ∈ M.accepts := M.append_mem_acceptsFrom.mpr
      (M.mem_acceptsFrom.mpr ⟨r,hr,M.mem_evalFrom_iff_exists.mpr ⟨state j,takeMem,h⟩⟩)
    have z := short _ a
    simp only [List.length_append,List.length_take,List.length_drop] at z; omega
  have inj : Function.Injective state := by
    intro i j e; rcases lt_trichotomy i j with h|h|h
    · exact (diff i j h e).elim
    · exact h
    · exact (diff j i h e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

/-- **The suffix-ten language is accepted by the given NFA and cannot use fewer states.**
Over the binary alphabet, the machine accepts precisely words ending with true then false.
Its shortest accepted word has length two. Therefore every NFA without ε-transitions, with
any finite type of states and any sets of start and accept states, that accepts the same
language has at least three states, and the construction attains that bound.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercise 2.2(1), p. 82; Exercise 2.24, p. 88; proof of Theorem 2.9.1, pp. 69–70,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Exercise 2.2(1) asks for
a three-state NFA accepting the binary words ending in 10. The matching lower bound is the
book's DFA bound of Exercise 2.24, carried over to NFAs by the pigeonhole argument in the
proof of Theorem 2.9.1, as in `lower`. -/
theorem optimal : (∀ w, w ∈ ten.accepts ↔ ∃ u, w=u++[true,false]) ∧
    ∀ {S : Type} [Fintype S] (M : NFA Bool S), M.accepts=ten.accepts → 3 ≤ Fintype.card S := by
  have inv (w : List Bool) : 0 ∈ ten.eval w ∧
      (1 ∈ ten.eval w ↔ ∃ u, w=u++[true]) ∧ (2 ∈ ten.eval w ↔ ∃ u, w=u++[true,false]) := by
    induction w using List.reverseRecOn with
    | nil => simp [NFA.eval,NFA.evalFrom_nil,ten]
    | append_singleton w a ih =>
      have step (q : Fin 3) : q ∈ ten.eval (w++[a]) ↔
          q=0 ∨ a=true ∧ q=1 ∨ (1 ∈ ten.eval w ∧ a=false ∧ q=2) := by
        rw [NFA.eval_append_singleton,NFA.mem_stepSet]
        change (∃ p ∈ ten.eval w, (p=0 ∧ q=0) ∨ (p=0 ∧ a=true ∧ q=1) ∨
          (p=1 ∧ a=false ∧ q=2)) ↔ _
        constructor
        · rintro ⟨p,hp,⟨_,z⟩|⟨_,h,z⟩|⟨rfl,h,z⟩⟩
          · exact Or.inl z
          · exact Or.inr (Or.inl ⟨h,z⟩)
          · exact Or.inr (Or.inr ⟨hp,h,z⟩)
        · rintro (z|⟨h,z⟩|⟨hp,h,z⟩)
          · exact ⟨0,ih.1,Or.inl ⟨rfl,z⟩⟩
          · exact ⟨0,ih.1,Or.inr (Or.inl ⟨rfl,h,z⟩)⟩
          · exact ⟨1,hp,Or.inr (Or.inr ⟨rfl,h,z⟩)⟩
      have last (b c : Bool) (u v : List Bool) : u++[b]=v++[c] ↔ u=v ∧ b=c := by
        constructor
        · intro h; have z := congrArg List.reverse h; simp at z; grind
        · rintro ⟨rfl,rfl⟩; rfl
      simp only [step,show [true,false]=[true]++[false] from rfl,←List.append_assoc,last]
      cases a <;> simp_all
  have lang (w) : w ∈ ten.accepts ↔ ∃ u, w=u++[true,false] := by
    rw [NFA.mem_accepts]; change (∃ q ∈ ({2} : Set (Fin 3)), q ∈ ten.eval w) ↔ _
    simpa only [Set.mem_singleton_iff,exists_eq_left] using (inv w).2.2
  refine ⟨lang,?_⟩; intro S inst M same
  apply lower M [true,false]
  · rw [same,lang]; exact ⟨[],rfl⟩
  · intro v h; rw [same,lang] at h; obtain ⟨u,rfl⟩ := h; simp

end NfaCuts
