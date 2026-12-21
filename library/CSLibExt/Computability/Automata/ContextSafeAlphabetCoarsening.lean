/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Which input-letter identifications preserve a DFA language? -/

@[expose] public section
namespace AlphabetMerge

/-- **Right-language agreement of equally coded letters is exactly safety of alphabet compression.**
A representative DFA gives the original verdict on every coded word precisely when, after
each reachable prefix, a one-letter substitution of equal code cannot be distinguished by
any continuation. Equivalently any two words with identical encodings have equal verdicts.
Thus a failed local test supplies a prefix and suffix witnessing loss of information.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.8, distinguishability by suffixes, pp. 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
distinguishing suffixes. This criterion applies them to a proposed alphabet code rather than
to state minimization. -/
theorem safe {A B Q : Type*} (M : DFA A Q) (code : A → B) (rep : B → A)
    (section' : ∀ b, code (rep b) = b) :
    let localTest := ∀ w a b, code a=code b → M.acceptsFrom (M.step (M.eval w) a)=
      M.acceptsFrom (M.step (M.eval w) b)
    let invariant := ∀ u v : List A, u.map code=v.map code → (u ∈ M.accepts ↔ v ∈ M.accepts)
    (localTest ↔ invariant) ∧
      (invariant ↔ ∀ u, (u.map code ∈ (M.comap rep).accepts ↔ u ∈ M.accepts)) := by
  intro localTest invariant
  have join (w v : List A) : M.eval (w++v)=M.evalFrom (M.eval w) v := M.evalFrom_of_append ..
  constructor
  · constructor
    · intro h u v eq
      have transport (l r : List A) (e : l.map code=r.map code) (w : List A) :
          l ∈ M.acceptsFrom (M.eval w) ↔ r ∈ M.acceptsFrom (M.eval w) := by
        induction l generalizing r w with
        | nil => simp_all
        | cons a l ih => cases r with
          | nil => simp at e
          | cons b r => obtain ⟨ab,lr⟩ := List.cons.inj e
                        change l ∈ M.acceptsFrom (M.step (M.eval w) a) ↔
                          r ∈ M.acceptsFrom (M.step (M.eval w) b)
                        rw [h w a b ab]; simpa [join] using ih r lr (w++[b])
      exact transport u v eq []
    · intro h w a b eq; ext z
      have f := h (w++a::z) (w++b::z) (by simp [eq])
      change M.eval _ ∈ M.accept ↔ M.eval _ ∈ M.accept at f
      change M.evalFrom _ z ∈ M.accept ↔ M.evalFrom _ z ∈ M.accept
      simpa only [join,DFA.evalFrom_cons] using f
  · constructor
    · intro h u; change (M.comap rep).evalFrom M.start _ ∈ M.accept ↔ _
      rw [DFA.evalFrom_comap]; apply h; simp [List.map_map,Function.comp_def,section']
    · intro h u v e; rw [←h u,←h v,e]

end AlphabetMerge
