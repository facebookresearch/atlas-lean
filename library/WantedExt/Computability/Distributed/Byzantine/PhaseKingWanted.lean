/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.Byzantine.PhaseKing

/-!
# Agreement by phase kings and by reduction to binary agreement
-/

namespace Cslib.Distributed.Byzantine.AgreementBound.AgreementProtocol

/-- **The phase-king protocol and the Turpin–Coan reduction.** Let `n` be the number of
processes, `t` the fault budget and `V` any type with decidable equality. Agreement requires
all correct processes to decide alike and to preserve a unanimous correct input, for every
choice of at most `t` faulty processes and every behavior of those processes.

* For `n > 4 * t`, any schedule of `t + 1` distinct kings gives Byzantine agreement in
  `2 * (t + 1)` rounds. Each phase exchanges preferences, then uses the king's majority
  unless the local majority occurs strictly more than `n / 2 + t` times. Messages are single
  values in `V`. For every input, fault set and adversary, even beyond the fault budget, the
  run delivers at most `2 * n ^ 3` values, counting self-messages and padding. This communication
  bound is derived here and proved in CSLibExt as `card_messageTrace_phaseKing_le`.
* For `n > 3 * t`, if a binary protocol reaches Byzantine agreement in `T` rounds, the
  Turpin–Coan extension reaches agreement on `V` in `T + 2` rounds with the same fault budget,
  for any common fallback value (needed only when `V` is nonempty).

Sources:
- [J. Aspnes, *Byzantine Agreement* (§§2.2.1–2.2.3)][aspnesByzantineAgreement], crediting
  Berman, Garay and Perry. The source counts active messages for bit inputs; it does not prove
  the displayed bound for all slots including padding. Here the cost unit is one value of `V`,
  not one bit.
- [R. Turpin and B. A. Coan, *Extending Binary Byzantine Agreement to Multivalued Byzantine
  Agreement* (Description of the Extension and Proof of Correctness)][turpinCoan1984Extension]. -/
public theorem_wanted phaseKing_and_turpinCoan (G V : Type*) [Fintype G] [DecidableEq G]
    [DecidableEq V] (t : ℕ) :
    (4 * t < Fintype.card G → ∀ kings : Fin (t + 1) ↪ G,
      let P := phaseKing (V := V) t kings
      let rounds := 2 * (t + 1)
      P.Solves t rounds ∧
        ∀ (x : G → V) (faulty : Finset G) (adv : ℕ → G → G → V),
          (P.messageTrace x faulty adv rounds).card ≤ 2 * Fintype.card G ^ 3) ∧
    (3 * t < Fintype.card G →
      ∀ {σ M : Type*} (Q : AgreementProtocol G Bool σ M) (T : ℕ), Q.Solves t T →
        ∀ fallback : Nonempty V → V, (Q.turpinCoan t fallback).Solves t (T + 2))

end Cslib.Distributed.Byzantine.AgreementBound.AgreementProtocol
