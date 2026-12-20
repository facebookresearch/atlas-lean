/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Mathlib.Data.PNat.Basic

/-!
# Efficient interactive machines

Finite-control probabilistic multi-tape machines communicate through fixed-width bit messages.
A transition reads the current message, tape-head symbols and one fresh fair bit, performs one
`Turing.Action`, and may return a message. The security parameter is supplied in unary on the
read-only input tape. Work tapes, head positions and control state persist between invocations.

## Main definitions

* `Machine`: a finite-control interactive machine, and `Machine.run`, its executions in an
  environment.
* `Machine.haltingProbability` and `Machine.overrunProbability`: the probability that it halts, and
  the probability that its own steps exceed a deadline.
* `efficientInteractiveMachine`: efficiency, a polynomial deadline exceeded with at most negligible
  probability in every environment.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4 (§2.4.3,
  Definition 2.11 and footnote 3, pp. 32–33)][boneh2017graduate]
-/

@[expose] public section

namespace Cslib.Crypto.Framework.Interactive

open scoped ENNReal

/-- A message has a fixed number of bits, independent of the security parameter. -/
abbrev Message (width : ℕ) := Fin width → Bool

/-- An unrestricted environment chooses the next input from the completed message transcript.
Conditional distributions also allow private randomness and memory; there is no computation
bound. -/
abbrev Environment (width : ℕ) := List (Message width × Message width) → PMF (Message width)

/-- A finite-control interactive machine with binary work tapes. A halting transition returns
its final outgoing message. The finite transition table describes one elementary machine step. -/
structure Machine (tapes states width : ℕ) where
  initialState : Fin (states + 1)
  transition : Fin (states + 1) → Option Bool → (Fin tapes → Option Bool) →
    Message width → Bool → Turing.Action tapes Bool (Fin (states + 1)) × Option (Message width)
  haltReplies : ∀ q a b m r, (transition q a b m r).1.state = none →
    (transition q a b m r).2.isSome = true

attribute [nolint docBlame] Machine.initialState Machine.transition Machine.haltReplies

/-- An execution keeps the persistent machine configuration, current incoming message,
completed transcript, invocation status, and cumulative number of machine steps. -/
structure Execution (tapes states width : ℕ) (κ : ℕ+) where
  configuration : Turing.Cfg tapes Bool (Fin (states + 1)) (List.replicate κ.val true)
  incoming : Message width
  transcript : List (Message width × Message width)
  awaiting : Bool
  steps : ℕ

attribute [nolint docBlame] Execution.configuration Execution.incoming Execution.transcript
  Execution.awaiting Execution.steps

/-- Initial execution before the first incoming message is delivered. -/
def Machine.initial {tapes states width : ℕ} (M : Machine tapes states width) (κ : ℕ+) :
    Execution tapes states width κ :=
  ⟨Turing.Cfg.init M.initialState (List.replicate κ.val true), fun _ => false, [], true, 0⟩

/-- One scheduling transition. Environment input delivery costs no machine steps; an active
machine performs exactly one tape action. Halting is absorbing and returning a reply preserves
all machine memory and the accumulated step count. -/
noncomputable def Machine.advance {tapes states width : ℕ} (M : Machine tapes states width)
    (κ : ℕ+) (E : Environment width) (x : Execution tapes states width κ) :
    PMF (Execution tapes states width κ) :=
  match x.configuration.state with
  | none => PMF.pure x
  | some q =>
    if x.awaiting then
      (E x.transcript).map fun m => { x with incoming := m, awaiting := false }
    else
      fairCoin.map fun r =>
        let result := M.transition q x.configuration.inputSymbol
          x.configuration.workTapeSymbols x.incoming r
        { configuration := result.1.apply x.configuration
          incoming := x.incoming
          transcript := match result.2 with
            | none => x.transcript
            | some m => x.transcript ++ [(x.incoming, m)]
          awaiting := result.2.isSome
          steps := x.steps + 1 }

/-- The distribution after a finite number of scheduling transitions, including input deliveries. -/
noncomputable def Machine.run {tapes states width : ℕ} (M : Machine tapes states width)
    (κ : ℕ+) (E : Environment width) : ℕ → PMF (Execution tapes states width κ)
  | 0 => PMF.pure (M.initial κ)
  | n + 1 => (M.run κ E n).bind (M.advance κ E)

/-- Probability of ever signaling halt, as the supremum over `n` of the probability that the
execution is halted after `n` transitions. Infinite executions remain represented by the missing
probability mass. -/
noncomputable def Machine.haltingProbability {tapes states width : ℕ}
    (M : Machine tapes states width) (κ : ℕ+) (E : Environment width) : ℝ≥0∞ :=
  ⨆ n : ℕ, (M.run κ E n).toOuterMeasure {x | x.configuration.Halted}

/-- The separate standing assumption that the machine halts almost surely in every environment. -/
def Machine.AlmostSurelyHalts {tapes states width : ℕ} (M : Machine tapes states width) : Prop :=
  ∀ (κ : ℕ+) (E : Environment width), M.haltingProbability κ E = 1

/-- Probability that lifetime machine time exceeds a deadline. Input deliveries add no machine
steps and the counter is never reset at a reply, so the supremum counts overruns arbitrarily late
in the interaction, across invocations, without charging the environment's work. -/
noncomputable def Machine.overrunProbability {tapes states width : ℕ}
    (M : Machine tapes states width) (κ : ℕ+) (E : Environment width) (deadline : ℕ) : ℝ :=
  (⨆ n : ℕ, (M.run κ E n).toOuterMeasure {x | deadline < x.steps}).toReal

/-- **Efficient interactive machines.** On the domain of interactive machines that almost
surely halt for every positive security parameter and every environment (the separate standing
assumption of footnote 3), efficiency means that there exist a polynomial deadline `p` and a
nonnegative negligible error `ε` such that, for every positive security parameter `κ` and every
possibly computationally unbounded environment `E`, the probability that the sum of the
machine's own steps over all invocations until it signals halt exceeds `p.eval κ.val` is at most
`ε κ.val`. Both witnesses are uniform over parameters and environments. Messages have the
fixed width of the machine; longer words can be sent through successive messages. This is a
probabilistic lifetime bound, with almost-sure halting supplied independently.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4,
September 2017, §2.4.3, pp. 32–33, Definition 2.11 and footnote 3, https://toc.cryptobook.us/. -/
def efficientInteractiveMachine (tapes states width : ℕ) :
    {Efficient : {M : Machine tapes states width // M.AlmostSurelyHalts} → Prop //
      ∀ M, Efficient M ↔
        ∃ p : Polynomial ℕ, ∃ ε : ℕ → ℝ,
          (∀ n, 0 ≤ ε n) ∧ NegligibleAdv ε ∧
          ∀ (κ : ℕ+) (E : Environment width),
            M.val.overrunProbability κ E (p.eval κ.val) ≤ ε κ.val} :=
  ⟨fun M => ∃ p : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      (∀ n, 0 ≤ ε n) ∧ NegligibleAdv ε ∧
      ∀ (κ : ℕ+) (E : Environment width),
        M.val.overrunProbability κ E (p.eval κ.val) ≤ ε κ.val,
    fun _ => Iff.rfl⟩

end Cslib.Crypto.Framework.Interactive
