/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Spec

@[expose] public section

/-!
# Rule-independent bounded strategy certificates

Goals are arbitrary predicates on results. At a player node the strategy chooses
an action, but must cover every permitted successor of that action. Opponent
and environment nodes cover every legal action and successor. This distinction
is necessary for nondeterministic adjudication; a player cannot choose a favorable
outcome of an action whose result is not under that player's control.
-/
namespace Go
universe u v w
namespace GameSpec

variable (g : GameSpec.{u, v, w}) (winner : Color) (goal : g.Result → Prop)

/-- A proof-carrying strategy with an upper bound on its remaining transitions.
Missing results and empty reply sets cannot be accepted by vacuous quantification. -/
inductive Certificate : g.State → Nat → Type (max u v w) where
  | stop {s n} (terminal : g.Terminal s)
      (hasResult : ∃ o, g.ResultAt s o)
      (good : ∀ o, g.ResultAt s o → goal o) : Certificate s n
  | choose {s n} (owner : g.controller s = .player winner) (action : g.Action)
      (enabled : ∃ t, g.Step s action t)
      (next : ∀ t, g.Step s action t → Certificate t n) : Certificate s (n + 1)
  | respond {s n} (owner : g.controller s ≠ .player winner)
      (enabled : ∃ m t, g.Step s m t)
      (next : ∀ m t, g.Step s m t → Certificate t n) : Certificate s (n + 1)

/-- Executions consistent with a certificate's selected player actions. -/
inductive Follows : {s : g.State} → {n : Nat} → Certificate g winner goal s n →
    List (g.Action × g.State) → g.State → Prop where
  | stop {s n terminal hasResult good} :
      Follows (Certificate.stop (s := s) (n := n) terminal hasResult good) [] s
  | choose {s n owner action enabled next t moves final}
      (step : g.Step s action t) (tail : Follows (next t step) moves final) :
      Follows (Certificate.choose (s := s) (n := n) owner action enabled next)
        ((action, t) :: moves) final
  | respond {s n owner enabled next m t moves final}
      (step : g.Step s m t) (tail : Follows (next m t step) moves final) :
      Follows (Certificate.respond (s := s) (n := n) owner enabled next)
        ((m, t) :: moves) final

theorem Follows.legal {s n} {cert : g.Certificate winner goal s n} {moves final}
    (trace : g.Follows winner goal cert moves final) : g.Path s moves final := by
  induction trace with
  | stop => exact .nil _
  | choose step _ ih => exact .cons step ih
  | respond step _ ih => exact .cons step ih

theorem Follows.sound {s n} {cert : g.Certificate winner goal s n} {moves final}
    (trace : g.Follows winner goal cert moves final) :
    g.Terminal final ∧ moves.length ≤ n ∧
      (∃ o, g.ResultAt final o) ∧ (∀ o, g.ResultAt final o → goal o) := by
  induction trace with
  | @stop s n terminal hasResult good => exact ⟨terminal, by simp, hasResult, good⟩
  | choose step tail ih =>
      obtain ⟨terminal, bound, hasResult, good⟩ := ih
      exact ⟨terminal, by simpa using Nat.succ_le_succ bound, hasResult, good⟩
  | respond step tail ih =>
      obtain ⟨terminal, bound, hasResult, good⟩ := ih
      exact ⟨terminal, by simpa using Nat.succ_le_succ bound, hasResult, good⟩

/-- A certificate always admits a complete legal realization; an empty universal
branch cannot silently prove a win. All allowed realizations are sound above. -/
theorem Certificate.has_realization {s n} (cert : g.Certificate winner goal s n) :
    ∃ moves final, g.Follows winner goal cert moves final := by
  induction cert with
  | stop => exact ⟨[], _, .stop⟩
  | choose owner action enabled next ih =>
      obtain ⟨t, step⟩ := enabled
      obtain ⟨moves, final, trace⟩ := ih t step
      exact ⟨(action, t) :: moves, final, .choose step trace⟩
  | respond owner enabled next ih =>
      obtain ⟨m, t, step⟩ := enabled
      obtain ⟨moves, final, trace⟩ := ih m t step
      exact ⟨(m, t) :: moves, final, .respond step trace⟩

/-- Terminal goals cannot be bypassed by choosing a move or an empty reply set. -/
theorem Certificate.at_terminal {s n} (cert : g.Certificate winner goal s n)
    (terminal : g.Terminal s) :
    (∃ o, g.ResultAt s o) ∧ (∀ o, g.ResultAt s o → goal o) := by
  cases cert with
  | stop _ hasResult good => exact ⟨hasResult, good⟩
  | choose owner action enabled next =>
      obtain ⟨t, step⟩ := enabled
      exact False.elim (g.terminal_no_step terminal step)
  | respond owner enabled next =>
      obtain ⟨m, t, step⟩ := enabled
      exact False.elim (g.terminal_no_step terminal step)

end GameSpec
end Go
