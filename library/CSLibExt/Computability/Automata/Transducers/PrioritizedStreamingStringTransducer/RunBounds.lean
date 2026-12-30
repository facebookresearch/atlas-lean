/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.PrioritizedStreamingStringTransducer

/-!
# Transition counts in prioritized streaming string transducers

Every run reading a word of length `n` takes exactly `n` letter transitions and at most
`(n + 1) * k` ε-transitions, where `k` counts the machine's ordered ε-edges.
In `run_transition_counts`, a run need not end in a final state: the output table in
`AcceptsFrom` assigns the empty word to every state, leaving the moves and updates unchanged.
-/

namespace Cslib.Automata.PSST.Machine

variable {Q A X : Type*} [DecidableEq Q] {M : Machine Q A X}

private theorem epsilon_target {c : Config Q A X} {p : Q} (he : (none, p) ∈ M.enabled c) :
    p ∈ M.high c.state ++ M.low c.state := by
  unfold enabled at he
  apply List.mem_append.mpr
  cases hw : c.unread <;> simp [hw] at he <;> exact he.imp And.left And.left

private theorem counts_from {c : Config Q A X} {es : List (Move Q A)} {y : List A}
    (h : M.AcceptsFrom c es y) (E : Finset (Q × Q))
    (hE : ∀ q p, p ∈ M.high q ++ M.low q → (q, p) ∈ E) (hs : c.seen ⊆ E) :
    es.countP (fun e => e.1.isSome) = c.unread.length ∧
      es.countP (fun e => e.1.isNone) + c.seen.card ≤ (c.unread.length + 1) * E.card := by
  induction h with
  | @stop c y hf =>
    have hu : c.unread = [] := by
      cases hw : c.unread with
      | nil => rfl
      | cons => simp [finish, hw] at hf
    simpa [hu] using Finset.card_le_card hs
  | @step c e es y he _ ih =>
    have hf := M.enabled_front he
    rcases e with ⟨_ | a, p⟩
    · change (c.state, p) ∉ c.seen at hf
      have ht := hE _ _ (epsilon_target he)
      have hnext := ih (Finset.insert_subset ht hs)
      simpa [advance, Finset.card_insert_of_notMem hf, List.countP_cons, ← Nat.add_assoc,
        Nat.add_right_comm] using hnext
    · obtain ⟨tail, ht⟩ := hf
      have hnext := ih (Finset.empty_subset _)
      simp only [advance, ht, List.tail_cons, Finset.card_empty, Nat.add_zero] at hnext
      simpa [List.countP_cons, ht, Nat.succ_mul] using
        And.intro (congrArg Nat.succ hnext.1) (Nat.add_le_add hnext.2 (Finset.card_le_card hs))

public theorem run_transition_counts [Fintype Q] (M : Machine Q A X) {w : List A}
    {es : List (Move Q A)}
    (h : ({ M with output := fun _ => some [] } : Machine Q A X).AcceptsFrom (M.init w) es []) :
    es.countP (fun e => e.1.isSome) = w.length ∧
      es.countP (fun e => e.1.isNone) ≤ (w.length + 1) *
        (Finset.univ.filter (fun e : Q × Q => e.2 ∈ M.high e.1 ++ M.low e.1)).card := by
  let E := Finset.univ.filter (fun e : Q × Q => e.2 ∈ M.high e.1 ++ M.low e.1)
  have hE : ∀ q p, p ∈ M.high q ++ M.low q → (q, p) ∈ E := by
    intro q p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  simpa only [init, Finset.card_empty, Nat.add_zero] using
    counts_from h E hE (Finset.empty_subset _)

end Cslib.Automata.PSST.Machine
