/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Cslib.Foundations.Semantics.LTS.Divergence

/-!
# Traces, failures and divergences of a process

Extract the finite CSP observations of a state of a labelled transition system, using CSLib's
saturated multistep transitions and infinite silent divergence.

## References

* [A. W. Roscoe, *The Theory and Practice of Concurrency*][Roscoe1997], Prentice Hall, 1997,
  author's 2005 revision, §7.4.1, “Extracting failures and divergences”, pp. 174–175.

[Roscoe1997]: https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf
-/

namespace Cslib.LTS

variable {State Event : Type*} (lts : LTS State (Option (Option Event)))

/-- An admissible CSP observation is an ordinary event list, optionally followed by termination
(`none`). -/
@[expose] public def cspAdmissible (s : List (Option Event)) : Prop :=
  ∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]

/- A stable state can refuse disabled labels; a state offering termination can refuse any set
not containing the termination signal, even if it has silent transitions. -/
private def cspRefuses (q : State) (X : Set (Option Event)) : Prop :=
  (¬ lts.HasOutLabel q none ∧ ¬ lts.HasOutLabel q (some none) ∧
    ∀ a ∈ X, ¬ lts.HasOutLabel q (some a)) ∨
  (lts.HasOutLabel q (some none) ∧ none ∉ X)

/-- **Traces, failures and divergences of a process.** For any CSLib labelled transition system
on `State` with alphabet `Option (Option Event)`, the outer `none` is silent ($\tau$), `some none`
is termination ($\checkmark$), and `some (some a)` is ordinary event $a$. Observations use
`Option Event`, with `none` for $\checkmark$; an admissible trace is a finite ordinary word
(possibly empty) with an optional final $\checkmark$. A weak run along an observation list
`s` is a finite run whose labels, after dropping $\tau$, are `s` (lifted by `some`).

For the state `p`, the result contains `((traces, failures), divergences, (traces⊥, failures⊥))`:

* `traces` contains exactly the admissible lists `s` for which `p` has a weak run along `s`
  to some state `q`.
* `failures` contains exactly the pairs `(s, X)` where `s` is admissible and such a run exists
  to a state `q` and either `s` ends in $\checkmark$ (every refusal set is allowed), or `q`
  refuses `X`. A state refuses `X` if it has neither a $\tau$ nor a $\checkmark$ transition
  and no outgoing label in `X`, or if it has a $\checkmark$ transition and $\checkmark \notin X$.
  Refusal sets are arbitrary sets of ordinary events and the termination signal, not necessarily
  finite, and cannot contain $\tau$.
* `divergences` contains exactly `u ++ v` for ordinary words `u` and admissible suffixes `v`
  such that a weak run from `p` along `u` reaches a state with an infinite all-$\tau$ run.
  The suffix need not be executable.
* `traces⊥` is the union of `traces` and `divergences`; `failures⊥` adds every refusal set
  after every trace in `divergences` to `failures`.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*]
(https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf), author's 2005 revision, §7.4.1,
pp. 174–175. -/
public def cspObservations (p : State) :
    (Set (List (Option Event)) × Set (List (Option Event) × Set (Option Event))) ×
      Set (List (Option Event)) ×
      (Set (List (Option Event)) × Set (List (Option Event) × Set (Option Event))) :=
  let traces : Set (List (Option Event)) :=
    {s | cspAdmissible s ∧ ∃ q, lts.SMTr p (s.map some) q}
  let failures : Set (List (Option Event) × Set (Option Event)) :=
    {f | cspAdmissible f.1 ∧ ∃ q, lts.SMTr p (f.1.map some) q ∧
      (f.1.getLast? = some none ∨ cspRefuses lts q f.2)}
  let divergences : Set (List (Option Event)) :=
    {s | ∃ (u : List Event) (v : List (Option Event)), s = u.map some ++ v ∧
      cspAdmissible v ∧ ∃ q, lts.SMTr p (u.map (some ∘ some)) q ∧ lts.Divergent q}
  ((traces, failures), divergences, (traces ∪ divergences, failures ∪ {f | f.1 ∈ divergences}))

public section

variable {lts} {p : State} {s : List (Option Event)} {X : Set (Option Event)}

/-- **Trace membership.** A list is a trace of `p` exactly when it is an ordinary word with
an optional final termination signal and a saturated run from `p` reads the list. -/
theorem mem_csp_traces_iff :
    s ∈ (lts.cspObservations p).1.1 ↔
      (∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]) ∧
      ∃ q, lts.SMTr p (s.map some) q :=
  Iff.rfl

/-- **Failure membership.** A pair `(s, X)` is a failure of `p` exactly when `s` is an ordinary
word with an optional final termination signal and a saturated run along `s` reaches a state `q`
such that `s` ends in termination, or `q` has neither a silent nor a termination step and offers
no label in `X`, or `q` offers termination and `X` omits the termination signal. -/
theorem mem_csp_failures_iff :
    (s, X) ∈ (lts.cspObservations p).1.2 ↔
      (∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]) ∧
      ∃ q, lts.SMTr p (s.map some) q ∧
        (s.getLast? = some none ∨
          (¬ lts.HasOutLabel q none ∧ ¬ lts.HasOutLabel q (some none) ∧
            ∀ a ∈ X, ¬ lts.HasOutLabel q (some a)) ∨
          (lts.HasOutLabel q (some none) ∧ none ∉ X)) :=
  Iff.rfl

/-- **Divergence membership.** A list belongs to the divergence set of `p` exactly when it is an
ordinary prefix that reaches a divergent state by a saturated run, followed by an arbitrary
ordinary suffix with an optional final termination signal. -/
theorem mem_csp_divergences_iff :
    s ∈ (lts.cspObservations p).2.1 ↔
      ∃ (u : List Event) (v : List (Option Event)), s = u.map some ++ v ∧
        (∃ w : List Event, v = w.map some ∨ v = w.map some ++ [none]) ∧
        ∃ q, lts.SMTr p (u.map (some ∘ some)) q ∧ lts.Divergent q :=
  Iff.rfl

/-- **Flooded trace membership.** A list is a flooded trace of `p` exactly when it is a trace
or belongs to the divergence set. -/
theorem mem_csp_flooded_traces_iff :
    s ∈ (lts.cspObservations p).2.2.1 ↔
      s ∈ (lts.cspObservations p).1.1 ∨ s ∈ (lts.cspObservations p).2.1 :=
  Iff.rfl

/-- **Flooded failure membership.** A pair `(s, X)` is a flooded failure of `p` exactly when it
is a failure or `s` belongs to the divergence set, irrespective of `X` in the latter case. -/
theorem mem_csp_flooded_failures_iff :
    (s, X) ∈ (lts.cspObservations p).2.2.2 ↔
      (s, X) ∈ (lts.cspObservations p).1.2 ∨ s ∈ (lts.cspObservations p).2.1 :=
  Iff.rfl

end

end Cslib.LTS
