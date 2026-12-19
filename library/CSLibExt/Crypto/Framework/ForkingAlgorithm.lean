/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Fork

/-!
# The forking algorithm of an oracle program answered from a tape

An oracle program `P` gets coins `s` and asks queries in `X` whose answers lie in a finite nonempty
set `H`;
it outputs nothing (`none`, the failure symbol) or a position `J : Fin q` and a side output `y`.
It runs against a tape `t : Fin q → H`: the query asked when the query counter is `i` gets the
answer `t i`, whatever it asks, repeated queries included (`tapeOracle`, run with
`OracleComp.runStateful`). A run is valid when it names a position at which a query was asked and
asks at most `q` queries (`validRun`).

The forking algorithm of Bellare and Neven draws coins `s` and a uniform tape `t`, and runs `P`.
If the run is valid and names `J`, it reruns `P` on the same coins with the tape that keeps the
answers of `t` before position `J` and takes those of a fresh uniform tape `t'` from `J` on
(`forkTape J t t'`). It succeeds when the rerun is valid, names the same position `J`, and
`t J ≠ t' J`, and then returns `J` and both side outputs (`forkingAlgorithm`). The accepting
probability is the probability that a single run is valid (`acceptingProb`).

The forking algorithm `fork` of `CSLibExt.Crypto.Framework.Fork` is a different algorithm: it runs
the program against a lazy random oracle, which answers a repeated query from its memo table, and
forks only at a fresh query.

## Main definitions

* `tapeOracle t`: the stateful oracle that answers the query at counter `i` with `t i`.
* `validRun P s t`: the position and side output of a valid run, or `none`.
* `forkingExperiment P s t t'`: one forking experiment on given coins and tapes.
* `forkingAlgorithm C P`: the forking algorithm with coins drawn from `C`.
* `acceptingProb C P`: the probability that a single run is valid.

## References

* [M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma* (Section 3)][bellare2006multisignatures]
* [D. Pointcheval and J. Stern, *Security Arguments for Digital Signatures and Blind Signatures*
  (Section 2.1)][pointcheval2000security]
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF

/-- **Answers from a tape.** The stateful oracle that answers the query asked when the query
counter is `i`, whatever the query is, with the entry `t i` of the tape `t : Fin q → H` while
`i < q`, and with a fixed element of `H` (chosen by `Classical.arbitrary`) once the tape is
exhausted, which is this definition's convention. -/
noncomputable def tapeOracle {X H : Type*} [Nonempty H] {q : ℕ} (t : Fin q → H) : ℕ → X → H :=
  fun i _ => if h : i < q then t ⟨i, h⟩ else Classical.arbitrary H

/-- **A valid run.** Run the oracle program `P` on coins `s` against `tapeOracle t`, from query
counter `0`, so that the query asked at counter `i < q` gets the answer `t i`. The result is
`some (J, y)` when the run outputs `some (J, y)`, a query was asked when the counter was `J`, and
no query was asked when the counter was `q`, that is, the run asked at most `q` queries; otherwise
it is `none`. Positions are counter values, so they start at `0`. -/
noncomputable def validRun {S X H β : Type*} [Nonempty H] {q : ℕ}
    (P : S → OracleComp X H (Option (Fin q × β))) (s : S) (t : Fin q → H) :
    Option (Fin q × β) :=
  match (OracleComp.runStateful (tapeOracle t) 0 (P s)).1 with
  | none => none
  | some (J, y) =>
    if (OracleComp.queryAt (tapeOracle t) 0 (P s) J).isSome ∧
        (OracleComp.queryAt (tapeOracle t) 0 (P s) q).isNone then
      some (J, y)
    else none

/-- **One forking experiment.** On coins `s` and tapes `t` and `t'`: if the run of `P` on `s`
with the tape `t` is valid (`validRun`) and names the position `J` with side output `y`, rerun `P`
on `s` with the tape `forkTape J t t'`, which keeps the answers `t i` for `i < J` and takes the
answers `t' i` for `i ≥ J`. The result is `some (J, y, y')` when the rerun is valid, names the same
position `J` with side output `y'`, and `t J ≠ t' J`; otherwise it is `none`. -/
noncomputable def forkingExperiment {S X H β : Type*} [Nonempty H] [DecidableEq H] {q : ℕ}
    (P : S → OracleComp X H (Option (Fin q × β))) (s : S) (t t' : Fin q → H) :
    Option (Fin q × β × β) :=
  match validRun P s t with
  | none => none
  | some (J, y) =>
    match validRun P s (forkTape J t t') with
    | none => none
    | some (J', y') => if J' = J ∧ t J ≠ t' J then some (J, y, y') else none

/-- **The forking algorithm** of an oracle program `P` whose queries get answers in the finite
nonempty set `H` and which names a position `J : Fin q` or fails (`none`). Draw coins `s` from the
distribution `C` and two independent uniform tapes `t, t' : Fin q → H`, and run
`forkingExperiment P s t t'`: run `P` on `s`, answering the query asked at counter `i` with `t i`;
fail unless the run names a position `J` at which a query was asked and asks at most `q` queries;
otherwise rerun `P` on `s` with the answers `t i` for `i < J` and `t' i` for `i ≥ J`, and succeed,
returning `J` and both side outputs, when the rerun satisfies the same conditions, names the same
`J`, and `t J ≠ t' J`. A failure is the outcome `none`.

The entries `t' i` with `i < J` are drawn but never used. One arbitrary distribution `C` on the
coin type `S` (which may hold an input together with the coins), in place of the source's input
generator and uniform coins, and runs with more than `q` queries counting as failures, are this
definition's conventions. The definition allows every `q` and every finite nonempty `H`, including
`q = 0` and a single answer, which the source's Lemma 1 excludes (it assumes `q ≥ 1` and at least
two answers). With `q = 0` there is no position, so the algorithm always fails (derived here).
This is a definition only: it states no bound, and Lemma 1's lower bound on the success
probability of the forking algorithm is a separate statement.

Source: [M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General
Forking Lemma* (Section 3, the algorithm `F_A` of Lemma 1)][bellare2006multisignatures], for the
abstract model: an algorithm that receives the answers `h_1, …, h_q` as inputs and returns an
index in `{0, …, q}`, with `0` for failure, and whose forking algorithm returns `(1, σ, σ')` on
success; the oracle program answered from a tape, the positions counted from `0`, the validity
conditions and the return of `J` with both side outputs are this definition's choices. Background:
[D. Pointcheval and J. Stern, *Security Arguments for Digital Signatures and Blind Signatures*
(Section 2.1 and Fig. 7)][pointcheval2000security], whose oracle replay attack reruns an attacker
on the same random tape against a random oracle that keeps the answers before the forked query
and gives new answers from it on; answering the query at counter `i` with `t i`, repeated
queries included, is this definition's choice. -/
noncomputable def forkingAlgorithm {S X H β : Type*} [Fintype H] [Nonempty H] [DecidableEq H]
    {q : ℕ} (C : PMF S) (P : S → OracleComp X H (Option (Fin q × β))) :
    PMF (Option (Fin q × β × β)) :=
  C.bind fun s => (uniformOfFintype (Fin q → H)).bind fun t =>
    (uniformOfFintype (Fin q → H)).map (forkingExperiment P s t)

/-- **The accepting probability** of an oracle program `P`: the probability that a single run is
valid (`validRun`), that is, names a position at which a query was asked and asks at most `q`
queries, when the coins `s` are drawn from `C` and the tape `t : Fin q → H` is uniform, for a
finite nonempty answer set `H`. One arbitrary distribution `C` on the coins, in place of the
source's input generator and uniform coins, is this definition's convention. With `q = 0` no run is
valid, so the probability is `0` (derived here). This is a definition only: it states no bound.

Source: [M. Bellare and G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General
Forking Lemma* (Section 3, Lemma 1)][bellare2006multisignatures], where the accepting probability
is the probability that the returned index is at least `1`; the validity conditions are this
definition's choices. -/
noncomputable def acceptingProb {S X H β : Type*} [Fintype H] [Nonempty H] {q : ℕ} (C : PMF S)
    (P : S → OracleComp X H (Option (Fin q × β))) : ℝ :=
  winProb (C.bind fun s =>
    (uniformOfFintype (Fin q → H)).map fun t => (validRun P s t).isSome)

end Cslib.Crypto.Framework
