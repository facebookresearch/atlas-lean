/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression.Verifier
import Mathlib.Tactic

/-!
# Polynomial advice from masked AND compression

One close slot suffices to reject a positive input. Negative inputs have disjoint answers
in every selected slot, so that the verifier certifies the complement.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

/-- A decision language admitting short masked answers with the separation property and
polynomial-time slot evaluation belongs to coNP/poly. -/
theorem mem_coNPPoly {L : DecisionProblem} (h : Compressible L) : L ∈ coNPPoly := by
  classical
  obtain ⟨p, run, hr, hA⟩ := h
  obtain ⟨q, V, hv, hv'⟩ := exists_verifier p hr
  have step (n : ℕ) : ∃ a : List Bool, a.length ≤ q.eval n ∧ ∀ x : Word n,
      (¬ L (List.ofFn x)) ↔ ∃ w : List Bool, w.length ≤ q.eval n ∧ V ((List.ofFn x, a), w) := by
    obtain ⟨m, hm, A, ha, he⟩ := hA n
    obtain ⟨S, hS, hpos, hcov⟩ := exists_cover L A
    choose coins hc using fun s => exists_coins (probe A s)
    let pair := fun s => (probe A s, coins s)
    obtain ⟨a, ha', hva⟩ := hv' n m hm (S.map pair) (by simpa using hS) (by
      intro z hz
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
      exact he s)
    refine ⟨a, ha', fun x => ?_⟩
    rw [← hva]
    constructor
    · intro hx z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      exact (hc s x).1 (ha s (hpos s hs) x hx)
    · intro hx hyes
      obtain ⟨s, hs, hs'⟩ := hcov x hyes
      exact Bool.noConfusion ((hc s x).2 hs' |>.symm.trans (hx (pair s) (List.mem_map_of_mem hs)))
  choose a ha h using step
  refine ⟨q, a, ha, q, V, hv, fun x => ?_⟩
  change (!L x) = true ↔ _
  simpa using h x.length x.get

end Cslib.Complexity.AndCompression
