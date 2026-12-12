/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs

public section

namespace Cslib.LTS

def ic3FramesInv {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) : Prop :=
  F 0 = initial ∧
  (∀ (i : ℕ), i < k → F i ⊆ F (i + 1)) ∧
  (∀ (i : ℕ), i < k → F i ⊆ safe) ∧
  (∀ (i : ℕ), i < k → ∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ F (i + 1))

def ic3Strengthen {State Label : Type*} (lts : Cslib.LTS State Label)
    (initial safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    1 ≤ i ∧ i ≤ k ∧
    (∃ s a t, s ∈ F i ∧ lts.Tr s a t ∧ t ∉ safe ∧ s ∉ c) ∧
    initial ⊆ c ∧
    (∀ s a t, s ∈ (F (i - 1) ∩ c) → lts.Tr s a t → t ∈ c) ∧
    (∀ (j : ℕ), 1 ≤ j → j ≤ i → F' j = F j ∩ c) ∧
    (∀ (j : ℕ), ¬(1 ≤ j ∧ j ≤ i) → F' j = F j)

def ic3Propagate {State Label : Type*} (lts : Cslib.LTS State Label)
    (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  ∃ (i : ℕ) (c : Set State),
    i < k ∧ F i ⊆ c ∧
    (∀ s a t, s ∈ F i → lts.Tr s a t → t ∈ c) ∧
    F' (i + 1) = F (i + 1) ∩ c ∧
    (∀ (j : ℕ), j ≠ i + 1 → F' j = F j)

def ic3NewFrame {State Label : Type*} (lts : Cslib.LTS State Label)
    (safe : Set State) (k : ℕ) (F F' : ℕ → Set State) : Prop :=
  F k ⊆ safe ∧
  (∀ s a t, s ∈ F k → lts.Tr s a t → t ∈ safe) ∧
  F' (k + 1) = safe ∧
  (∀ (j : ℕ), j ≤ k → F' j = F j)

/-- **Frame invariants of IC3.** Let `lts` be a labelled transition system with finitely many
states, initial states `initial` and safe states `safe` (transition images are over all labels).
Either some `initial` state lies outside `safe` (counterexample of length `0`), or some one-step
successor of `initial` lies outside `safe` (counterexample of length `1`), or both length-`0` and
length-`1` checks succeed. When both succeed and frames `F 0, …, F k` satisfy the frame
invariants (`ic3FramesInv`: `F 0 = initial`, `F i ⊆ F (i + 1)`, `F i ⊆ safe`, and successors of
`F i` in `F (i + 1)`, all for `i < k`), each IC3 rule preserves them: strengthening
(`ic3Strengthen`) intersects `F 1, …, F i`, for some `1 ≤ i ≤ k`, with a set of states `c` that
contains `initial`, contains every successor of a state of `F (i - 1) ∩ c`, and excludes some
state of `F i` that has a successor outside `safe`; propagation (`ic3Propagate`) intersects
`F (i + 1)`, for some `i < k`, with a set of states `c` that contains `F i` and every successor
of a state of `F i`; adding a frame (`ic3NewFrame`) keeps `F 0, …, F k` and sets
`F (k + 1) = safe` once `F k` and its successors lie in `safe`, after which the invariants hold
for `F 0, …, F (k + 1)`. Moreover, if `F i = F (i + 1)` for some `i < k`, then `F i` is inductive
from `initial` (`Cslib.LTS.InductiveFrom`), `F i ⊆ safe`, and every state reachable from
`initial` (`Cslib.LTS.reachableFrom`) lies in `safe`.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets. -/
theorem_wanted ic3_frameInvariants_preservation_convergence
    {State Label : Type*} (lts : Cslib.LTS State Label) [Finite State]
    (initial safe : Set State) (k : ℕ) (F : ℕ → Set State) :
    (∃ s, s ∈ initial ∧ s ∉ safe) ∨
    (∃ s a t, s ∈ initial ∧ lts.Tr s a t ∧ t ∉ safe) ∨
    ((initial ⊆ safe) ∧
     (∀ s a t, s ∈ initial → lts.Tr s a t → t ∈ safe) ∧
     (lts.ic3FramesInv initial safe k F →
       (∀ (F' : ℕ → Set State),
         lts.ic3Strengthen initial safe k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3Propagate k F F' → lts.ic3FramesInv initial safe k F') ∧
       (∀ (F' : ℕ → Set State),
         lts.ic3NewFrame safe k F F' → lts.ic3FramesInv initial safe (k + 1) F') ∧
       (∀ (i : ℕ), i < k → F i = F (i + 1) →
         lts.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ lts.reachableFrom initial ⊆ safe)))

end Cslib.LTS
