/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.InductiveInvariant

/-!
# Tests for inductive invariants of hybrid automata

A set `S` of modes that contains the initial modes and is closed under the edges gives the
inductive invariant of the pairs whose mode lies in `S`: every execution keeps its mode in `S`,
every reachable state has its mode in `S`, and so does every state of a larger set of safe modes.
-/

namespace ControlTheory.Hybrid

variable {Q : Type*} {n : ℕ}

-- Modes in a set `S` that contains the initial modes and is closed under edges stay in `S`.
example (H : Automaton Q n) (S : Set Q) (hinit : ∀ s ∈ H.init, s.1 ∈ S)
    (hedge : ∀ q q', (q, q') ∈ H.edges → q ∈ S → q' ∈ S) :
    (∀ (N : WithTop ℕ) (tr : Trajectory Q n N), H.IsExecution tr →
      ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ), t ∈ (tr.time.interval i).times →
        tr.mode i t ∈ S) ∧ ∀ s ∈ H.reachable, s.1 ∈ S := by
  obtain ⟨h1, h2, -⟩ := H.inductive_invariant_contains_reachable (M := {s | s.1 ∈ S})
    (fun s hs => hinit s hs) (fun _ _ hq _ _ _ _ _ _ _ _ => hq)
    (fun q q' _ he hq _ _ _ => hedge q q' he hq)
  exact ⟨fun N tr hex i t ht => h1 N tr hex i t ht, fun s hs => h2 hs⟩

-- A set `S'` of safe modes containing `S` is never left.
example (H : Automaton Q n) (S S' : Set Q) (hSS' : S ⊆ S') (hinit : ∀ s ∈ H.init, s.1 ∈ S)
    (hedge : ∀ q q', (q, q') ∈ H.edges → q ∈ S → q' ∈ S) :
    ∀ s ∈ H.reachable, s.1 ∈ S' := by
  obtain ⟨-, -, h3⟩ := H.inductive_invariant_contains_reachable (M := {s | s.1 ∈ S})
    (fun s hs => hinit s hs) (fun _ _ hq _ _ _ _ _ _ _ _ => hq)
    (fun q q' _ he hq _ _ _ => hedge q q' he hq)
  exact fun s hs => ((h3 {s | s.1 ∈ S'} fun s hs => hSS' hs).2 hs)

end ControlTheory.Hybrid
