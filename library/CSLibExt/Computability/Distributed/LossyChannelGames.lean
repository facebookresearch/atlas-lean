/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Cslib.Distributed.LossyChannelGames

/-- **Channel guard.** A guard accepts every word, accepts just the empty word
$\varepsilon$, or accepts exactly the words whose first letter is a specified $m$. -/
inductive ChannelGuard (M : Type) where
  /-- **Unconditional guard.** Every word passes. -/
  | always
  /-- **Emptiness guard.** The word $w$ passes exactly when $w=\varepsilon$. -/
  | empty
  /-- **First-letter guard.** The word $w$ passes exactly when $w=mv$ for some $v$. -/
  | front (m : M)

/-- **Channel operation.** An operation preserves the word, appends a specified
letter at the rear, or removes a specified matching letter from the front. -/
inductive ChannelOperation (M : Type) where
  /-- **Unchanged channel.** The new word is the old word $w$. -/
  | keep
  /-- **Channel write.** The new word is $wm$ when the old word is $w$. -/
  | write (m : M)
  /-- **Channel read.** The new word is $v$ exactly when the old word is $mv$. -/
  | read (m : M)

/-- **Lossy channel game data.** For state space $S$, observation space $O$ and
label sets $\Sigma_0,\Sigma_1$, a record consists of a map $S\to O$ and predicates
for initial states, moves, enabled labels, proposals, rounds, histories, finite
and infinite plays, and solvability. The record imposes no conditions on these
fields; the definition of the lossy channel game specifies their values. -/
structure ChannelGameData (S O L₀ L₁ : Type) where
  /-- **Initial states.** A predicate on $S$ for designating starting states. -/
  initial : S → Prop
  /-- **Labeled move.** A relation on triples $(s,a,t)$ of a source state, a label
  $a\in\Sigma_0\sqcup\Sigma_1$ and a target state. -/
  move : S → Sum L₀ L₁ → S → Prop
  /-- **State observation.** A map $S\to O$ assigning an observation to each state. -/
  observe : S → O
  /-- **Enabled labels.** A predicate on pairs $(o,a)\in O\times\Sigma_0$ for
  designating labels as enabled at an observation. -/
  enabled : O → L₀ → Prop
  /-- **Allowed proposal.** A predicate on a state $s$ and a proposal $b$,
  where $b$ is either a label in $\Sigma_0$ or the symbol $\bot$. -/
  allowed : S → Option L₀ → Prop
  /-- **Legal round.** A predicate on quadruples $(s,b,a,t)$ of a source state,
  a proposal, a response label and a target state. -/
  legalRound : S → Option L₀ → Sum L₀ L₁ → S → Prop
  /-- **Finite play prefix.** A predicate on a finite list of state–proposal–label
  triples and a final state, for designating play prefixes. -/
  legalHistory : List (S × Option L₀ × Sum L₀ L₁) → S → Prop
  /-- **Finite play.** A predicate on a finite list of state–proposal–label
  triples and a final state, for designating complete finite plays. -/
  finitePlay : List (S × Option L₀ × Sum L₀ L₁) → S → Prop
  /-- **Infinite play.** A predicate on three sequences indexed by $\mathbb N$:
  a sequence of states, a sequence of proposals and a sequence of labels. -/
  infinitePlay : (Nat → S) → (Nat → Option L₀) → (Nat → Sum L₀ L₁) → Prop
  /-- **Solving predicate.** A predicate on a Boolean objective selector, a
  bound $n\in\mathbb N$ and a priority function $O\to\{0,\ldots,n\}$. -/
  solvable : Bool → (n : Nat) → (O → Fin (n + 1)) → Prop

end Cslib.Distributed.LossyChannelGames
