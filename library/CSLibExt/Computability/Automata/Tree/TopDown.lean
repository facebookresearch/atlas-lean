/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.BottomUp
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma

/-!
# Top-down finite tree automata

A rewrite assigns a state to each occurrence of a subterm, starting at the root.
Reading the same rules upwards identifies these assignments with bottom-up runs.
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

/-- A top-down finite tree automaton over the finite ranked alphabet of function
symbols of `L` has a finite state set `Q`, a set of initial states and a finite
relation of rules. At a symbol `f` of arity `n`, a rule from state `q` assigns an
ordered tuple of `n` states to the children. The tuple is empty for a constant.
There may be zero, one or several rules for a given state and symbol.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 2008,
<https://inria.hal.science/hal-03367725>: Section 1.6, the definition of top-down NFTAs
and, in Proposition 1.6.2, of top-down DFTAs (not read; unverified).

Source: F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest, 1984;
reissued with a preface to the second edition as arXiv:1509.06233, 2015, with the
original numbering: Section 2.2, the nondeterministic root-to-frontier (NDR) recognizers,
and Section 2.11 (deterministic root-to-frontier recognizers) (not read; unverified). -/
structure TopDownTreeAutomaton (L : Language) (Q : Type*) [Finite (Symbol L)] [Finite Q] where
  /-- States from which a rewrite may start at the root. -/
  initial : Set Q
  /-- Allowed assignments of child states for a parent state and symbol. -/
  step : ∀ {n : ℕ}, Q → L.Functions n → (Fin n → Q) → Prop

namespace TopDownTreeAutomaton

variable {L : Language} {Q : Type*} [Finite (Symbol L)] [Finite Q]

/-- The rules of `A`, indexed by ranked symbol, parent state and ordered child
tuple, form a finite set by `Set.toFinite` on the finite type of such choices. -/
theorem finite_rules (A : TopDownTreeAutomaton L Q) :
    {r : Σ f : Symbol L, Q × (Fin f.1 → Q) | A.step r.2.1 r.1.2 r.2.2}.Finite :=
  Set.toFinite _

/-- A complete rewrite of a ground term starting in state `q` chooses a rule at the
root and rewrites every child in the state prescribed by that rule. A constant
still needs a rule, and has no child obligations.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 2008,
<https://inria.hal.science/hal-03367725>: Section 1.6, the definition of top-down NFTAs
and, in Proposition 1.6.2, of top-down DFTAs (not read; unverified).

Source: F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest, 1984;
reissued with a preface to the second edition as arXiv:1509.06233, 2015, with the
original numbering: Section 2.2, the nondeterministic root-to-frontier (NDR) recognizers,
and Section 2.11 (deterministic root-to-frontier recognizers) (not read; unverified). -/
inductive Rewrites (A : TopDownTreeAutomaton L Q) : Q → L.Term Empty → Prop
  /-- Apply a rule at a node and complete all its child rewrites. -/
  | func {n : ℕ} {q : Q} {f : L.Functions n} {ts : Fin n → L.Term Empty} {qs : Fin n → Q} :
      A.step q f qs → (∀ i, Rewrites A (qs i) (ts i)) → Rewrites A q (.func f ts)

/-- The language of `A` consists of the ground terms admitting a complete downward
rewrite from some initial state.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 2008,
<https://inria.hal.science/hal-03367725>: Section 1.6, the definition of top-down NFTAs
and, in Proposition 1.6.2, of top-down DFTAs (not read; unverified).

Source: F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest, 1984;
reissued with a preface to the second edition as arXiv:1509.06233, 2015, with the
original numbering: Section 2.2, the nondeterministic root-to-frontier (NDR) recognizers,
and Section 2.11 (deterministic root-to-frontier recognizers) (not read; unverified). -/
def language (A : TopDownTreeAutomaton L Q) : Set (L.Term Empty) :=
  {t | ∃ q ∈ A.initial, A.Rewrites q t}

/-- A top-down automaton is deterministic when it has exactly one initial state
and for each parent state and ranked symbol there is at most one tuple of child
states allowed by a rule. A transition may be missing.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding,
S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 2008,
<https://inria.hal.science/hal-03367725>: Section 1.6, the definition of top-down NFTAs
and, in Proposition 1.6.2, of top-down DFTAs (not read; unverified).

Source: F. Gécseg and M. Steinby, *Tree Automata*, Akadémiai Kiadó, Budapest, 1984;
reissued with a preface to the second edition as arXiv:1509.06233, 2015, with the
original numbering: Section 2.2, the nondeterministic root-to-frontier (NDR) recognizers,
and Section 2.11 (deterministic root-to-frontier recognizers) (not read; unverified). -/
def Deterministic (A : TopDownTreeAutomaton L Q) : Prop :=
  (∃! q, q ∈ A.initial) ∧
    ∀ ⦃n : ℕ⦄ (q : Q) (f : L.Functions n) ⦃v w : Fin n → Q⦄,
      A.step q f v → A.step q f w → v = w

/-- Read the rules of `A` upwards, using the initial set as the final set.
The state type, ranked alphabet and order of the children are unchanged. -/
def toBottomUp (A : TopDownTreeAutomaton L Q) : BottomUpTreeAutomaton L Q where
  final := A.initial
  step f qs q := A.step q f qs

/-- A complete rewrite of `t` from `q` exists exactly when the same rules read
upwards give a run on all positions of `t` with root state `q`. -/
theorem rewrites_iff_exists_run (A : TopDownTreeAutomaton L Q) (t : L.Term Empty) (q : Q) :
    A.Rewrites q t ↔ ∃ r, A.toBottomUp.IsRun t r ∧ r .root = q := by
  induction t generalizing q with
  | var x => exact x.elim
  | func f ts ih =>
    rw [A.toBottomUp.exists_run_func_iff]
    constructor
    · rintro ⟨hstep, hchild⟩
      exact ⟨_, hstep, fun i => (ih i _).mp (hchild i)⟩
    · rintro ⟨qs, hstep, hchild⟩
      exact .func hstep (fun i => (ih i _).mpr (hchild i))

/-- Reading a top-down automaton's rules upwards and its initial states as final
states preserves its language of ground terms. -/
theorem language_toBottomUp (A : TopDownTreeAutomaton L Q) :
    A.toBottomUp.language = A.language := by
  ext t
  rw [A.toBottomUp.mem_language_iff]
  simp only [language, Set.mem_ofPred_eq, rewrites_iff_exists_run]
  rfl

end TopDownTreeAutomaton

end Cslib.Automata
