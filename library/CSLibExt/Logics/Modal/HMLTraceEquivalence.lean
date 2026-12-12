/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.HMLSourceSyntax
public import Cslib.Foundations.Semantics.LTS.TraceEq

/-! # Trace equivalence and the negation-free, conjunction-free fragment

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.1 and §2.2, Theorem 2.3, p. 142.
-/

@[expose] public section

namespace Cslib.Logic.Modal.HML

variable {State Label : Type*}

/-- Prefix a formula by the diamonds of a word in execution order: the
first observation is the outermost diamond. The empty word changes nothing.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.2, p. 141. -/
def diamondWord (w : List Label) (φ : Formula Label) : Formula Label :=
  w.foldr Formula.diamond φ

/-- The formula testing whether the observation word is executable, with
truth at its end. The empty word is tested by truth itself.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.2, p. 141, example (a). -/
def traceFormula (w : List Label) : Formula Label := diamondWord w .truth

/-- The formulas of the paper's fragment `𝒩` are precisely the finite
sequences of diamonds over truth, including the empty sequence.

Derived here by structural induction on the source syntax.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.2, p. 142, Theorem 2.3. -/
theorem mem_traceFragment_iff (φ : Formula Label) :
    φ ∈ traceFragment Label ↔ ∃ w : List Label, traceFormula w = φ := by
  constructor
  · intro h
    induction φ with
    | truth => exact ⟨[], rfl⟩
    | conj _ _ _ _ => exact h.2.elim
    | neg _ _ => exact h.1.elim
    | diamond a φ ih =>
      obtain ⟨w, rfl⟩ := ih h
      exact ⟨a :: w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact ⟨trivial, trivial⟩
    | cons _ _ ih => exact ih

/-- An arbitrary formula prefixed by the diamonds of a word holds exactly
when there is an experiment along that word ending in a state satisfying
that formula. This uses the pinned multistep transition relation.

Derived here by list induction and the single-diamond satisfaction rule.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.1 and §2.2, pp. 139–141. -/
theorem holds_diamondWord (lts : LTS State Label) (w : List Label)
    (φ : Formula Label) (s : State) :
    (diamondWord w φ).Holds lts s ↔ ∃ t, lts.MTr s w t ∧ φ.Holds lts t := by
  induction w generalizing s with
  | nil => simp [diamondWord]
  | cons a w ih =>
    simp only [diamondWord, List.foldr_cons, Formula.holds_diamond, LTS.MTr.cons_iff]
    change (∃ t, lts.Tr s a t ∧ (diamondWord w φ).Holds lts t) ↔ _
    simp only [ih]
    constructor
    · rintro ⟨t, hst, v, htv, hφ⟩
      exact ⟨v, ⟨t, hst, htv⟩, hφ⟩
    · rintro ⟨v, ⟨t, hst, htv⟩, hφ⟩
      exact ⟨t, hst, v, htv, hφ⟩

/-- The word test holds exactly when that word is one of the state's traces.
The ending state is arbitrary, not necessarily terminal.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.1 and §2.2, p. 141, example (a). -/
theorem holds_traceFormula (lts : LTS State Label) (w : List Label) (s : State) :
    (traceFormula w).Holds lts s ↔ w ∈ lts.traces s := by
  simp [traceFormula, holds_diamondWord, LTS.mem_traces_iff]

/-- Hennessy–Milner Theorem 2.3: two states have the same traces exactly
when they agree on all formulas with neither negation nor conjunction.
This uses no determinism, finite-state assumption, or image-finiteness.
The fragment contains only truth and iterated existential diamonds.

Derived here using the exact normal form and the word-test equivalence.

Source: Hennessy and Milner, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>,
§2.2, Theorem 2.3, p. 142. -/
theorem homTraceEq_iff_agreeOn_traceFragment (lts : LTS State Label) (s t : State) :
    lts.HomTraceEq s t ↔ AgreeOn lts (traceFragment Label) s t := by
  constructor
  · intro h φ hφ
    obtain ⟨w, rfl⟩ := (mem_traceFragment_iff φ).1 hφ
    change (traceFormula w).Holds lts s ↔ (traceFormula w).Holds lts t
    simp only [holds_traceFormula, show lts.traces s = lts.traces t from h]
  · intro h
    apply Set.ext
    intro w
    have hm : traceFormula w ∈ traceFragment Label :=
      (mem_traceFragment_iff _).2 ⟨w, rfl⟩
    have ht := h _ hm
    change (traceFormula w).Holds lts s ↔ (traceFormula w).Holds lts t at ht
    simpa only [holds_traceFormula] using ht

end Cslib.Logic.Modal.HML
