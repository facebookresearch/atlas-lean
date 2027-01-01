/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.MonteCarlo
public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.DeriveCountable

/-!
# Key agreement with a shared oracle

Alice and Bob are interactive probabilistic polynomial-time machines with independent private
random tapes and access to one oracle `H : List Bool → List Bool`. They exchange public messages,
Alice sending the odd ones and Bob the even ones, and at the end each outputs a word.

* `turn`, `exchange` and `execute` run two parties at a fixed security parameter. A party is then
  a `Strategy`: it chooses its next action from the public messages and its own private record of
  queries and answers. The whole execution is one adaptive oracle algorithm
  (`Cslib.Crypto.Framework.OracleComp`), so both parties query the same oracle.
* A `Party` is a finite random-tape machine (`RandomTapeTM`) satisfying `RandomTapeTM.IsPPT`, with
  a polynomial budget for queries and word lengths. A `Protocol` is a pair of parties with a
  polynomial number of messages.
* `Protocol.agreementProb` and `Protocol.randomAgreementProb` are the probabilities that the two
  outputs agree, for a fixed oracle and for a `RandomOracle`; `Protocol.HasCompleteness` and
  `Protocol.HasRandomCompleteness` bound them from below.
* An `Eavesdropper` is an oracle algorithm that receives only the public messages;
  `Protocol.guessProb` and `Protocol.randomGuessProb` are its probabilities of outputting the word
  that Bob outputs.

An interactive machine is represented by its next-action function: at each activation the machine
reads the security parameter in unary, the public messages so far and the party's own queries and
answers so far, together with the party's random tape, which is the same at every activation. This
is the oracle version of the next-message functions of `CSLibExt.Complexity.KeyAgreement`, whose
parties have no oracle and keep no private record.

The records and the oracle algorithm agree: `queries_execute_perm` says that the queries of an
execution are exactly those listed in the two records.

The budget of a party keeps its messages, queries and view of the answers polynomially long, and
`Protocol.exists_polynomial_steps` deduces that its transitions, summed over the whole execution,
are bounded by one polynomial in the security parameter. The budget excludes no interactive machine
that runs for at most `p κ` steps in total: such a machine asks at most `p κ` queries and reads or
writes at most `p κ` bits of any word. Likewise a protocol with fewer messages than its number of
rounds can be padded with empty messages.

`Protocol.randomAgreementProb_eq_integral` and `Protocol.randomGuessProb_eq_integral` say that the
probabilities for a random oracle are the averages over the oracle of the probabilities for fixed
oracles.

## References

* B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An O(n²) Attack on any Key
  Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1 (p. 11),
  §§3.1–3.2 (pp. 11–13) (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.OracleKeyAgreement

open MeasureTheory Cslib.Crypto.Framework Cslib.Turing
open MetaMathlibExt.BitstringEncoding

/-! ### Executions at a fixed security parameter -/

/-- **Private record of a party.** A record consists of a finite list of pairs of binary words and a
natural number. During an execution the pairs are the party's own oracle queries, in the order
asked, each with the answer as the party read it, and the number counts the machine transitions that
the party has made so far.

Source: derived here. -/
structure Record where
  /-- The party's queries in the order asked, each with the answer as the party read it. -/
  log : List (List Bool × List Bool)
  /-- The number of machine transitions made so far. -/
  steps : ℕ
  deriving Countable

/-- **Strategy of a party.** A strategy chooses the next action of a party whose security parameter
and private random tape are fixed. It maps the list of public messages so far, in the order sent,
and the party's list of queries with their answers to a pair $(t, u)$. The natural number $t$ is the
number of machine transitions spent on the choice, and the binary word $u$ is the action: $u = 1x$
asks the oracle the query $x$, $u = 0w$ ends the party's turn with the word $w$, and the empty word
ends the turn with the empty word.

Source: derived here. -/
abbrev Strategy := List (List Bool) → List (List Bool × List Bool) → ℕ × List Bool

/-- **One turn of a party.** Let $f$ map each finite list of pairs of binary words to a pair of a
natural number and a binary word: it is a strategy whose public messages are fixed. Let $b$ and $q$
be natural numbers, and let the record $s$ consist of the list $\ell$ and the count $n$. The turn
from $s$ with $q$ queries left is the adaptive oracle algorithm, with binary words as queries and
answers, defined by recursion on $q$ as follows. Let $(t, u) = f(\ell)$.

- If $u = 1x$ and $q > 0$, let $x'$ be the first $b$ bits of $x$, or all of $x$ if it is shorter.
  The algorithm asks the query $x'$ and receives an answer $y$. It continues as the turn with
  $q - 1$ queries left from the record with count $n + t$ whose list is $\ell$ followed by
  $(x', y')$, where $y'$ is the first $b$ bits of $y$, or all of $y$.
- If $u = 1x$ and $q = 0$, the algorithm stops with the empty word.
- If $u = 0w$, it stops with the first $b$ bits of $w$, or all of $w$. If $u$ is empty, it stops
  with the empty word.

When it stops, its output is the word together with the record of list $\ell$ and count $n + t$.

Source: derived here. -/
def turn (f : List (List Bool × List Bool) → ℕ × List Bool) (b : ℕ) :
    ℕ → Record → OracleComp (List Bool) (List Bool) (List Bool × Record)
  | 0, s => match f s.log with
    | (t, true :: _) => .pure ([], ⟨s.log, s.steps + t⟩)
    | (t, u) => .pure (u.tail.take b, ⟨s.log, s.steps + t⟩)
  | q + 1, s => match f s.log with
    | (t, true :: x) => .liftBind (x.take b) fun y =>
        turn f b q ⟨s.log ++ [(x.take b, y.take b)], s.steps + t⟩
    | (t, u) => .pure (u.tail.take b, ⟨s.log, s.steps + t⟩)

/-- **State of a conversation.** It consists of the list of public messages so far, which are binary
words in the order sent, and the private records of Alice and of Bob.

Source: derived here. -/
structure Conversation where
  /-- The public messages so far, in the order sent. -/
  transcript : List (List Bool)
  /-- Alice's private record. -/
  alice : Record
  /-- Bob's private record. -/
  bob : Record
  deriving Countable

/-- **Exchange of messages.** Let $A$ and $B$ be the strategies of Alice and Bob, and let $a$ and
$b$ be natural numbers, their budgets. The exchange of $n$ messages is the adaptive oracle
algorithm, with binary words as queries and answers, defined by recursion on $n$. For $n = 0$ it
returns the state with no messages and with two empty records, both of count zero. For $n + 1$ it
first exchanges $n$ messages and then appends one more. Message number $n + 1$ is sent by Alice if
it is odd and by Bob if it is even: the sender takes one turn from its own record, in which its
strategy sees the first $n$ messages and may ask adaptive queries, with its budget as the number of
queries allowed and as the bound on word lengths. The word ending the turn is the message, the
sender's record is updated, and the other party's record is unchanged. All queries of both parties
are queries of this one algorithm, so they go to the same oracle.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). The formulation by strategies and budgets is
introduced here. -/
def exchange (A B : Strategy) (a b : ℕ) : ℕ → OracleComp (List Bool) (List Bool) Conversation
  | 0 => .pure ⟨[], ⟨[], 0⟩, ⟨[], 0⟩⟩
  | n + 1 => (exchange A B a b n).bind fun c =>
    if Even n then
      (turn (A c.transcript) a a c.alice).bind fun p => .pure ⟨c.transcript ++ [p.1], p.2, c.bob⟩
    else
      (turn (B c.transcript) b b c.bob).bind fun p => .pure ⟨c.transcript ++ [p.1], c.alice, p.2⟩

/-- **Result of an execution.** It consists of a conversation, namely all public messages in the
order sent and the final private records of Alice and of Bob, and of two binary words, the output
$s_A$ of Alice and the output $s_B$ of Bob.

Source: derived here. -/
structure Execution extends Conversation where
  /-- The word $s_A$ that Alice outputs. -/
  aliceOutput : List Bool
  /-- The word $s_B$ that Bob outputs. -/
  bobOutput : List Bool
  deriving Countable

/-- **Execution of two strategies.** Let $A$ and $B$ be the strategies of Alice and Bob, and let
$a$, $b$ and $n$ be natural numbers. The execution is the adaptive oracle algorithm, with binary
words as queries and answers, that exchanges $n$ messages with budgets $a$ and $b$ and then lets
each party take one last turn from its own record, in which its strategy sees all $n$ messages and
may again ask adaptive queries within its budget. The word ending Alice's last turn is her output
$s_A$, and the word ending Bob's is his output $s_B$. Neither output is sent to the other party.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). The formulation by strategies and budgets is
introduced here. -/
def execute (A B : Strategy) (a b n : ℕ) : OracleComp (List Bool) (List Bool) Execution :=
  (exchange A B a b n).bind fun c =>
    (turn (A c.transcript) a a c.alice).bind fun p =>
      (turn (B c.transcript) b b c.bob).bind fun q =>
        .pure ⟨⟨c.transcript, p.2, q.2⟩, p.1, q.1⟩

/-! ### Protocols -/

/-- **Interactive probabilistic polynomial-time party with an oracle.** A party consists of a finite
random-tape machine $M$, with any numbers of work tapes and control states, that is probabilistic
polynomial-time, and of a polynomial $p$ with natural-number coefficients, its budget. The machine
computes the party's next action from the security parameter $\kappa$ in unary, the public messages
so far and the party's own queries and answers so far. At security parameter $\kappa$ the party asks
at most $p(\kappa)$ queries in each turn, and only the first $p(\kappa)$ bits of each query, answer,
message and output count.

Source: derived here, as a next-action form of interactive machines. -/
structure Party where
  /-- The number of ordinary work tapes of the machine. -/
  workTapes : ℕ
  /-- The number of control states of the machine. -/
  states : ℕ
  /-- The finite random-tape machine that computes the next action. -/
  machine : RandomTapeTM workTapes states
  /-- The machine is probabilistic polynomial-time. -/
  isPPT : machine.IsPPT
  /-- The polynomial that bounds the queries in a turn and the lengths of words. -/
  budget : Polynomial ℕ

/-- **Strategy of a party at a fixed security parameter and random tape.** Let a party have machine
$M$, let $\kappa$ be a natural number and let $r$ be an assignment of bits to the cells of a random
tape indexed by the integers. On public messages $m$ and a list $\ell$ of queries with answers, the
strategy runs $M$ with random tape $r$ on the canonical binary encoding of the triple
$(1^\kappa, m, \ell)$, where $1^\kappa$ is the word of $\kappa$ ones. It returns the number of
transitions up to the first halt and the output word at that step. The machine is probabilistic
polynomial-time, so it always halts. The tape $r$ is the same at every activation.

Source: derived here. -/
noncomputable def Party.strategy (P : Party) (κ : ℕ) (r : ℤ → Bool) : Strategy := fun m l =>
  (P.machine.outcome (bitEncode (List.replicate κ true, m, l)) r).getD (0, [])

/-- **Key agreement protocol relative to an oracle.** A protocol consists of two interactive
probabilistic polynomial-time parties, Alice and Bob, and a polynomial with natural-number
coefficients whose value at the security parameter $\kappa$ is the number of rounds. In each round
one public message is sent: Alice sends the odd messages and Bob the even ones. The parties are
given $1^\kappa$, have independent private random tapes and query one oracle, each party without
seeing the other's queries. The sender may ask adaptive queries before sending its message. After
the last round Alice outputs a word $s_A$ and Bob a word $s_B$.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). The representation of the machines by
next-action functions is introduced here. -/
structure Protocol where
  /-- Alice, who sends the odd messages. -/
  alice : Party
  /-- Bob, who sends the even messages. -/
  bob : Party
  /-- The number of rounds, with one message in each, as a polynomial in the security parameter. -/
  rounds : Polynomial ℕ

/-- **Random oracle.** Let $\Omega$ be a measurable space. A random oracle on $\Omega$ consists of a
probability measure on $\Omega$ and, for every $\omega \in \Omega$, a function $H_\omega$ from
binary words to binary words, such that for all binary words $x$ and $y$ the event $H_\omega(x) = y$
is measurable. The answers may have any joint law; in particular they need not be independent or
uniform.

Source: derived here. -/
structure RandomOracle (Ω : Type*) [MeasurableSpace Ω] where
  /-- The probability measure on the sample space. -/
  law : Measure Ω
  /-- The measure has total mass one. -/
  isProbabilityMeasure_law : IsProbabilityMeasure law
  /-- The oracle at each sample point. -/
  oracle : Ω → List Bool → List Bool
  /-- For every query and every word, the event that the word is the answer is measurable. -/
  measurableSet_oracle : ∀ x y, MeasurableSet {ω | oracle ω x = y}

/-- **Passive eavesdropper.** For each security parameter and each list of public messages, an
eavesdropper is given by an adaptive oracle algorithm that queries the oracle with binary words,
receives binary words as answers, may draw private uniform elements of nonempty finite sets, and
outputs a binary word $s_E$, its guess for the output $s_B$ of Bob. It receives nothing else from an
execution: not the random tapes, the queries or the outputs of the parties. Its running time and its
number of queries are not restricted here.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
abbrev Eavesdropper := ℕ → List (List Bool) →
  (WithSample uniformFinFamily (OracleSig (List Bool) (List Bool))).FreeM (List Bool)

/-- **Law of the eavesdropper's guess.** For an eavesdropper $E$, a function $H$ from binary words
to binary words, a security parameter $\kappa$ and a list $m$ of public messages, this is the
distribution of the word that the algorithm of $E$ for $\kappa$ and $m$ outputs when every query $x$
is answered by $H(x)$ and its private draws are independent and uniform.

Source: derived here. -/
noncomputable def Eavesdropper.guess (E : Eavesdropper) (H : List Bool → List Bool) (κ : ℕ)
    (m : List (List Bool)) : PMF (List Bool) :=
  FreeM.evalPMF (withSampleOracle uniformFinFamily fun x => PMF.pure (H x)) (E κ m)

namespace Protocol

/-- **Execution of a protocol with a fixed oracle and fixed tapes.** For a protocol, a function $H$
from binary words to binary words, a security parameter $\kappa$ and a pair $(r_A, r_B)$ of random
tapes, this is the result of the execution in which Alice uses her machine with the tape $r_A$, Bob
uses his with the tape $r_B$, each has the value of its budget at $\kappa$, the number of messages
is the value at $\kappa$ of the protocol's number of rounds, and every query $x$ of either party is
answered by $H(x)$.

Source: derived here. -/
noncomputable def run (P : Protocol) (H : List Bool → List Bool) (κ : ℕ)
    (r : (ℤ → Bool) × (ℤ → Bool)) : Execution :=
  (execute (P.alice.strategy κ r.1) (P.bob.strategy κ r.2) (P.alice.budget.eval κ)
    (P.bob.budget.eval κ) (P.rounds.eval κ)).run H

/-- **Agreement probability for a fixed oracle.** For a protocol, a function $H$ from binary words
to binary words and a security parameter $\kappa$, this is the probability that $s_A = s_B$ in the
execution with oracle $H$. The probability is over the private random tapes of Alice and Bob, which
are independent, each with the law of independent fair bits.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
noncomputable def agreementProb (P : Protocol) (H : List Bool → List Bool) (κ : ℕ) : ℝ :=
  (RandomTapeTM.tapeLaw.prod RandomTapeTM.tapeLaw).real
    {r | (P.run H κ r).aliceOutput = (P.run H κ r).bobOutput}

/-- **Completeness for a fixed oracle.** Let $H$ be a function from binary words to binary words,
$\kappa$ a security parameter and $\rho$ a real number. A protocol has completeness at least $\rho$
relative to $H$ at $\kappa$ when $\Pr[s_A = s_B] \ge \rho$, the probability being over the
independent private random tapes of Alice and Bob.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
def HasCompleteness (P : Protocol) (H : List Bool → List Bool) (κ : ℕ) (ρ : ℝ) : Prop :=
  ρ ≤ P.agreementProb H κ

/-- **Guessing probability for a fixed oracle.** For a protocol, an eavesdropper, a function $H$
from binary words to binary words and a security parameter $\kappa$, this is the probability that
$s_E = s_B$, where $s_B$ is the output of Bob in the execution with oracle $H$ and $s_E$ is the
output of the eavesdropper when it is given $\kappa$ and all public messages of that execution and
queries the same $H$. The probability is over the private random tapes of Alice and Bob and the
private draws of the eavesdropper, all independent.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
noncomputable def guessProb (P : Protocol) (E : Eavesdropper) (H : List Bool → List Bool)
    (κ : ℕ) : ℝ :=
  (∫⁻ r, E.guess H κ (P.run H κ r).transcript (P.run H κ r).bobOutput
    ∂RandomTapeTM.tapeLaw.prod RandomTapeTM.tapeLaw).toReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Agreement probability for a random oracle.** For a protocol, a random oracle $H$ on a
measurable space and a security parameter $\kappa$, this is the probability that $s_A = s_B$ in the
execution with oracle $H$. The probability is over the choice of $H$ and the private random tapes of
Alice and Bob; $H$ is sampled independently of the tapes, which are independent of each other, each
with the law of independent fair bits.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
noncomputable def randomAgreementProb (P : Protocol) (O : RandomOracle Ω) (κ : ℕ) : ℝ :=
  (O.law.prod (RandomTapeTM.tapeLaw.prod RandomTapeTM.tapeLaw)).real
    {p | (P.run (O.oracle p.1) κ p.2).aliceOutput = (P.run (O.oracle p.1) κ p.2).bobOutput}

/-- **Completeness for a random oracle.** Let $H$ be a random oracle on a measurable space, $\kappa$
a security parameter and $\rho$ a real number. A protocol has completeness at least $\rho$ relative
to $H$ at $\kappa$ when $\Pr[s_A = s_B] \ge \rho$, the probability being over $H$ and the private
random tapes of Alice and Bob, all independent.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
def HasRandomCompleteness (P : Protocol) (O : RandomOracle Ω) (κ : ℕ) (ρ : ℝ) : Prop :=
  ρ ≤ P.randomAgreementProb O κ

/-- **Guessing probability for a random oracle.** For a protocol, an eavesdropper, a random oracle
$H$ on a measurable space and a security parameter $\kappa$, this is the probability that
$s_E = s_B$, where $s_B$ is the output of Bob in the execution with oracle $H$ and $s_E$ is the
output of the eavesdropper when it is given $\kappa$ and all public messages of that execution and
queries the same $H$. The probability is over the choice of $H$, the private random tapes of Alice
and Bob and the private draws of the eavesdropper, all independent.

Source: B. Barak and M. Mahmoody, *Merkle's Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on
any Key Agreement from Random Oracles*, arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1
(p. 11), §§3.1–3.2 (pp. 11–13) (not read; unverified). -/
noncomputable def randomGuessProb (P : Protocol) (E : Eavesdropper) (O : RandomOracle Ω)
    (κ : ℕ) : ℝ :=
  (∫⁻ p, E.guess (O.oracle p.1) κ (P.run (O.oracle p.1) κ p.2).transcript
      (P.run (O.oracle p.1) κ p.2).bobOutput
    ∂O.law.prod (RandomTapeTM.tapeLaw.prod RandomTapeTM.tapeLaw)).toReal

end Protocol

/-! ### Queries of an execution -/

section Queries

variable (H : List Bool → List Bool)

-- The same computation as the private `queries_bind` of `CSLibExt.Crypto.SymmetricKey.PRGFromPRF`.
private theorem queries_bind {α β : Type} (g : α → OracleComp (List Bool) (List Bool) β) :
    ∀ c : OracleComp (List Bool) (List Bool) α, OracleComp.queries H (PFunctor.FreeM.bind c g) =
      c.queries H ++ (g (c.run H)).queries H
  | .pure _ => rfl
  | .liftBind x k => congrArg (x :: ·) (queries_bind g (k (H x)))

private theorem queries_turn (f : List (List Bool × List Bool) → ℕ × List Bool) (b : ℕ) :
    ∀ q s, ((turn f b q s).run H).2.log.map Prod.fst =
      s.log.map Prod.fst ++ (turn f b q s).queries H
  | 0, s => by
    rw [turn]
    split <;> exact (List.append_nil _).symm
  | q + 1, s => by
    rw [turn]
    split
    · refine (queries_turn f b q _).trans ?_
      rw [List.map_append, List.append_assoc]
      rfl
    · exact (List.append_nil _).symm

/-- **The records hold every query.** Let $A$ and $B$ be the strategies of Alice and Bob, let $a$,
$b$ and $n$ be natural numbers and let $H$ be a function from binary words to binary words. In the
execution of $A$ and $B$ with budgets $a$ and $b$ and $n$ messages, run with the oracle $H$, the
list of all oracle queries is a permutation of the list of the queries in the final record of Alice
followed by those in the final record of Bob, repetitions included.

Source: derived here. -/
theorem queries_execute_perm (A B : Strategy) (a b n : ℕ) :
    ((execute A B a b n).queries H).Perm
      ((((execute A B a b n).run H).alice.log ++ ((execute A B a b n).run H).bob.log).map
        Prod.fst) := by
  have hx : ∀ n x, ((exchange A B a b n).queries H).count x =
      (((exchange A B a b n).run H).alice.log.map Prod.fst).count x +
        (((exchange A B a b n).run H).bob.log.map Prod.fst).count x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [exchange, OracleComp.run_bind, queries_bind, List.count_append, ih]
      split <;> rw [OracleComp.run_bind, queries_bind] <;>
        simp only [OracleComp.run, OracleComp.queries, queries_turn, List.count_append,
          List.append_nil] <;> omega
  refine List.perm_iff_count.2 fun x => ?_
  simp only [execute, OracleComp.run_bind, queries_bind, OracleComp.run, OracleComp.queries,
    queries_turn, List.count_append, List.append_nil, List.map_append, hx n x]
  omega

end Queries

/-! ### Resources of an execution -/

section Resources

open MetaMathlibExt.ComplexityTheory.PolyTime (len_nil len_cons len_pair len_bits)

private theorem length_bitEncode_list_le {α : Type} [MetaMathlibExt.BitstringEncoding α] {B : ℕ}
    (l : List α) (h : ∀ x ∈ l, (bitEncode x).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => rw [len_nil]; exact Nat.zero_le _
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [len_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- The input word of an activation is short when its messages and its record are.
private theorem length_view_le {κ N c L b : ℕ} {m : List (List Bool)}
    {l : List (List Bool × List Bool)} (hm : m.length ≤ N) (hw : ∀ w ∈ m, w.length ≤ c)
    (hl : l.length ≤ L) (he : ∀ e ∈ l, e.1.length ≤ b ∧ e.2.length ≤ b) :
    (bitEncode (List.replicate κ true, m, l)).length ≤
      6 * κ + 2 + 2 * (N * (6 * c + 1)) + L * (18 * b + 3) := by
  have h₁ := len_bits (List.replicate κ true)
  have h₂ : (bitEncode m).length ≤ m.length * (2 * (3 * c) + 1) :=
    length_bitEncode_list_le m fun w h => by
      have := hw w h
      rw [len_bits]; omega
  have h₃ : (bitEncode l).length ≤ l.length * (2 * (9 * b + 1) + 1) :=
    length_bitEncode_list_le l fun e h => by
      have := he e h
      rw [show e = (e.1, e.2) from rfl, len_pair, len_bits, len_bits]; omega
  have h₄ := Nat.mul_le_mul_right (2 * (3 * c) + 1) hm
  have h₅ := Nat.mul_le_mul_right (2 * (9 * b + 1) + 1) hl
  rw [show 6 * c + 1 = 2 * (3 * c) + 1 by omega, show 18 * b + 3 = 2 * (9 * b + 1) + 1 by omega,
    len_pair, len_pair]
  rw [List.length_replicate] at h₁
  omega

variable (H : List Bool → List Bool)

-- What a record can hold after `n` turns with budget `b`, if every activation takes at most `T`
-- transitions.
private def Bounded (b T n : ℕ) (s : Record) : Prop :=
  s.log.length ≤ n * b ∧ (∀ e ∈ s.log, e.1.length ≤ b ∧ e.2 = (H e.1).take b) ∧
    s.steps ≤ n * ((b + 1) * T)

private theorem turn_bounds {f : List (List Bool × List Bool) → ℕ × List Bool} {b T L : ℕ}
    (hf : ∀ l, l.length ≤ L → (∀ e ∈ l, e.1.length ≤ b ∧ e.2 = (H e.1).take b) → (f l).1 ≤ T) :
    ∀ (q : ℕ) (s : Record), s.log.length + q ≤ L →
      (∀ e ∈ s.log, e.1.length ≤ b ∧ e.2 = (H e.1).take b) →
      let p := (turn f b q s).run H
      p.1.length ≤ b ∧ p.2.log.length ≤ s.log.length + q ∧
        (∀ e ∈ p.2.log, e.1.length ≤ b ∧ e.2 = (H e.1).take b) ∧
        p.2.steps ≤ s.steps + (q + 1) * T
  | 0, s, hL, hs => by
    have ht := hf s.log (by omega) hs
    rw [turn]
    split <;> rename_i h <;> rw [h] at ht <;>
      refine ⟨?_, le_rfl, hs, ?_⟩ <;> simp_all [OracleComp.run]
  | q + 1, s, hL, hs => by
    have ht := hf s.log (by omega) hs
    rw [turn]
    split <;> rename_i h <;> rw [h] at ht
    · rename_i t x
      have ih := turn_bounds hf q
        ⟨s.log ++ [(x.take b, (H (x.take b)).take b)], s.steps + t⟩ (by simp; omega) (by
          intro e he
          rcases List.mem_append.1 he with he | he
          · exact hs e he
          · rw [List.mem_singleton.1 he]
            exact ⟨List.length_take_le _ _, rfl⟩)
      refine ⟨ih.1, ih.2.1.trans (by simp; omega), ih.2.2.1, ih.2.2.2.trans ?_⟩
      have : (q + 1 + 1) * T = (q + 1) * T + T := by ring
      dsimp only at ht ⊢
      omega
    · refine ⟨List.length_take_le _ _, Nat.le_add_right _ _, hs,
        Nat.add_le_add_left (ht.trans ?_) _⟩
      exact Nat.le_mul_of_pos_left _ (by omega)

private theorem bounded_turn {f : List (List Bool × List Bool) → ℕ × List Bool} {b T n : ℕ}
    {s : Record}
    (hf : ∀ l, l.length ≤ (n + 1) * b → (∀ e ∈ l, e.1.length ≤ b ∧ e.2 = (H e.1).take b) →
      (f l).1 ≤ T) (hs : Bounded H b T n s) :
    ((turn f b b s).run H).1.length ≤ b ∧ Bounded H b T (n + 1) ((turn f b b s).run H).2 := by
  obtain ⟨h₁, h₂, h₃⟩ := hs
  have hL : s.log.length + b ≤ (n + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨h₄, h₅, h₆, h₇⟩ := turn_bounds H hf b s hL h₂
  refine ⟨h₄, h₅.trans hL, h₆, h₇.trans ?_⟩
  rw [Nat.add_mul n, Nat.one_mul]
  omega

variable {H}

private theorem Bounded.succ {b T n : ℕ} {s : Record} (h : Bounded H b T n s) :
    Bounded H b T (n + 1) s :=
  ⟨h.1.trans (Nat.mul_le_mul_right _ n.le_succ), h.2.1,
    h.2.2.trans (Nat.mul_le_mul_right _ n.le_succ)⟩

-- The strategy spends at most `T` transitions on every input that can occur in `N` rounds.
private def StrategyBounded (H : List Bool → List Bool) (c b T N : ℕ) (A : Strategy) : Prop :=
  ∀ m l, m.length ≤ N → (∀ w ∈ m, w.length ≤ c) → l.length ≤ (N + 1) * b →
    (∀ e ∈ l, e.1.length ≤ b ∧ e.2 = (H e.1).take b) → (A m l).1 ≤ T

private theorem exchange_bounds {A B : Strategy} {a b T N : ℕ}
    (hA : StrategyBounded H (a + b) a T N A)
    (hB : StrategyBounded H (a + b) b T N B) : ∀ n ≤ N,
      ((exchange A B a b n).run H).transcript.length = n ∧
      (∀ w ∈ ((exchange A B a b n).run H).transcript, w.length ≤ a + b) ∧
      Bounded H a T n ((exchange A B a b n).run H).alice ∧
      Bounded H b T n ((exchange A B a b n).run H).bob
  | 0, _ => by
    rw [show (exchange A B a b 0).run H = ⟨[], ⟨[], 0⟩, ⟨[], 0⟩⟩ from rfl]
    simp [Bounded]
  | n + 1, hn => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := exchange_bounds hA hB n (by omega)
    rw [exchange, OracleComp.run_bind]
    set c := (exchange A B a b n).run H
    have hN {b : ℕ} : (n + 1) * b ≤ (N + 1) * b := Nat.mul_le_mul_right _ (by omega)
    split
    · obtain ⟨h₅, h₆⟩ := bounded_turn H
        (fun l hl he => hA c.transcript l (by omega) h₂ (hl.trans hN) he) h₃
      rw [OracleComp.run_bind]
      refine ⟨by simp [OracleComp.run, h₁], ?_, h₆, h₄.succ⟩
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact h₂ w hw
      · rw [List.mem_singleton.1 hw]; omega
    · obtain ⟨h₅, h₆⟩ := bounded_turn H
        (fun l hl he => hB c.transcript l (by omega) h₂ (hl.trans hN) he) h₄
      rw [OracleComp.run_bind]
      refine ⟨by simp [OracleComp.run, h₁], ?_, h₃.succ, h₆⟩
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact h₂ w hw
      · rw [List.mem_singleton.1 hw]; omega

private theorem execute_bounds {A B : Strategy} {a b T n : ℕ}
    (hA : StrategyBounded H (a + b) a T n A)
    (hB : StrategyBounded H (a + b) b T n B) :
    ((execute A B a b n).run H).transcript.length = n ∧
      Bounded H a T (n + 1) ((execute A B a b n).run H).alice ∧
      Bounded H b T (n + 1) ((execute A B a b n).run H).bob := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := exchange_bounds hA hB n le_rfl
  simp only [execute, OracleComp.run_bind]
  exact ⟨h₁, (bounded_turn H (fun l => hA _ l h₁.le h₂) h₃).2,
    (bounded_turn H (fun l => hB _ l h₁.le h₂) h₄).2⟩

private theorem Party.exists_strategyBounded (P : Party) (c N : Polynomial ℕ) : ∃ T : Polynomial ℕ,
    ∀ H κ r, StrategyBounded H (c.eval κ) (P.budget.eval κ) (T.eval κ) (N.eval κ)
      (P.strategy κ r) := by
  obtain ⟨t, ht⟩ := P.isPPT
  refine ⟨t.comp (6 * .X + 2 + 2 * (N * (6 * c + 1)) + (N + 1) * P.budget * (18 * P.budget + 3)),
    fun H κ r m l hm hw hl he => ?_⟩
  have hv := length_view_le (κ := κ) hm hw hl fun e h =>
    ⟨(he e h).1, (he e h).2 ▸ List.length_take_le _ _⟩
  have hh := ht (bitEncode (List.replicate κ true, m, l)) r
  have ho : ∃ t, (P.machine.run (bitEncode (List.replicate κ true, m, l)) r t).Halted := ⟨_, hh⟩
  classical
  rw [strategy, RandomTapeTM.outcome, dite_eq_left ho]
  refine (Nat.find_le hh).trans ?_
  simp only [Polynomial.eval_comp, Polynomial.eval_eq_sum_range (p := t)]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hv.trans ?_) i)
  simp

private theorem Protocol.exists_bounds (P : Protocol) : ∃ T : Polynomial ℕ, ∀ H κ r,
    (P.run H κ r).transcript.length = P.rounds.eval κ ∧
      Bounded H (P.alice.budget.eval κ) (T.eval κ) (P.rounds.eval κ + 1) (P.run H κ r).alice ∧
      Bounded H (P.bob.budget.eval κ) (T.eval κ) (P.rounds.eval κ + 1) (P.run H κ r).bob := by
  obtain ⟨T₁, h₁⟩ := P.alice.exists_strategyBounded (P.alice.budget + P.bob.budget) P.rounds
  obtain ⟨T₂, h₂⟩ := P.bob.exists_strategyBounded (P.alice.budget + P.bob.budget) P.rounds
  refine ⟨T₁ + T₂, fun H κ r => execute_bounds (fun m l hm hw hl he => ?_)
    fun m l hm hw hl he => ?_⟩ <;> rw [Polynomial.eval_add]
  · exact (h₁ H κ r.1 m l hm (by simpa using hw) hl he).trans (Nat.le_add_right _ _)
  · exact (h₂ H κ r.2 m l hm (by simpa using hw) hl he).trans (Nat.le_add_left _ _)

/-- **One message in every round.** For every protocol, every function $H$ from binary words to
binary words, every security parameter $\kappa$ and every pair of random tapes, the number of public
messages in the execution with oracle $H$ is the value at $\kappa$ of the protocol's number of
rounds.

Source: derived here. -/
theorem Protocol.length_transcript_run (P : Protocol) (H : List Bool → List Bool) (κ : ℕ)
    (r : (ℤ → Bool) × (ℤ → Bool)) : (P.run H κ r).transcript.length = P.rounds.eval κ :=
  (P.exists_bounds.choose_spec H κ r).1

/-- **Records of the two parties.** Consider an execution of a protocol with $m$ rounds at the
security parameter $\kappa$, where the oracle is a function $H$ from binary words to binary words
and the random tapes are arbitrary. If the budget of a party has the value $b$ at $\kappa$, the
final record of that party lists at most $(m + 1) b$ queries, and each query $x$ in it is paired
with the first $b$ bits of $H(x)$, or all of $H(x)$ if it is shorter. This holds for Alice and for
Bob with the same $H$.

Source: derived here. -/
theorem Protocol.log_run (P : Protocol) (H : List Bool → List Bool) (κ : ℕ)
    (r : (ℤ → Bool) × (ℤ → Bool)) :
    ((P.run H κ r).alice.log.length ≤ (P.rounds.eval κ + 1) * P.alice.budget.eval κ ∧
      ∀ e ∈ (P.run H κ r).alice.log, e.2 = (H e.1).take (P.alice.budget.eval κ)) ∧
    (P.run H κ r).bob.log.length ≤ (P.rounds.eval κ + 1) * P.bob.budget.eval κ ∧
      ∀ e ∈ (P.run H κ r).bob.log, e.2 = (H e.1).take (P.bob.budget.eval κ) := by
  obtain ⟨-, hA, hB⟩ := P.exists_bounds.choose_spec H κ r
  exact ⟨⟨hA.1, fun e he => (hA.2.1 e he).2⟩, hB.1, fun e he => (hB.2.1 e he).2⟩

/-- **Both parties run in polynomial time.** For every protocol there is a polynomial $T$ with
natural-number coefficients such that, for every function $H$ from binary words to binary words,
every security parameter $\kappa$ and every pair of random tapes, in the execution with oracle $H$
the machine of Alice makes at most $T(\kappa)$ transitions and the machine of Bob makes at most
$T(\kappa)$ transitions, summed over all its activations. The same $T$ serves all oracles and tapes.

Source: derived here. -/
theorem Protocol.exists_polynomial_steps (P : Protocol) : ∃ T : Polynomial ℕ, ∀ H κ r,
    (P.run H κ r).alice.steps ≤ T.eval κ ∧ (P.run H κ r).bob.steps ≤ T.eval κ := by
  obtain ⟨T, hT⟩ := P.exists_bounds
  refine ⟨(P.rounds + 1) * ((P.alice.budget + P.bob.budget + 1) * T), fun H κ r => ?_⟩
  obtain ⟨-, hA, hB⟩ := hT H κ r
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
  exact ⟨hA.2.2.trans (by gcongr; omega), hB.2.2.trans (by gcongr; omega)⟩

end Resources

/-! ### Averaging over a random oracle -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

-- Every value of the function is taken on a measurable set. Words, records and executions form
-- countable types, so this needs no σ-algebra on them.
private def Observable {α : Type*} (f : Ω → α) : Prop := ∀ x, MeasurableSet {ω | f ω = x}

private theorem Observable.const {α : Type*} (x : α) : Observable fun _ : Ω => x := fun y => by simp

private theorem Observable.measurable_bind {α β : Type*} [Countable α] [MeasurableSpace β]
    {f : Ω → α} {g : α → Ω → β} (hf : Observable f) (hg : ∀ x, Measurable (g x)) :
    Measurable fun ω => g (f ω) ω := by
  let _ : MeasurableSpace α := ⊤
  exact (measurable_from_prod_countable_right (f := fun p : α × Ω => g p.1 p.2) hg).comp
    ((measurable_to_countable' hf).prodMk measurable_id)

private theorem Observable.bind {α β : Type*} [Countable α] {f : Ω → α} {g : α → Ω → β}
    (hf : Observable f) (hg : ∀ x, Observable (g x)) : Observable fun ω => g (f ω) ω := fun y =>
  measurableSet_setOfPred.2 <| hf.measurable_bind (g := fun x ω => g x ω = y) fun x =>
    measurableSet_setOfPred.1 (hg x y)

private theorem Observable.run_bind {α β : Type} [Countable α] {H : Ω → List Bool → List Bool}
    {c : Ω → OracleComp (List Bool) (List Bool) α}
    {k : Ω → α → OracleComp (List Bool) (List Bool) β}
    (hc : Observable fun ω => (c ω).run (H ω)) (hk : ∀ x, Observable fun ω => (k ω x).run (H ω)) :
    Observable fun ω => OracleComp.run (H ω) (PFunctor.FreeM.bind (c ω) (k ω)) := by
  simp only [OracleComp.run_bind]
  exact hc.bind (g := fun x ω => (k ω x).run (H ω)) hk

private theorem observable_turn {H : Ω → List Bool → List Bool}
    (hH : ∀ x, Observable fun ω => H ω x)
    {f : Ω → List (List Bool × List Bool) → ℕ × List Bool} (hf : ∀ l, Observable fun ω => f ω l)
    (b : ℕ) : ∀ q s, Observable fun ω => (turn (f ω) b q s).run (H ω)
  | 0, s => by
    let g : ℕ × List Bool → Ω → List Bool × Record := fun p _ => match p with
      | (t, true :: _) => ([], ⟨s.log, s.steps + t⟩)
      | (t, w) => (w.tail.take b, ⟨s.log, s.steps + t⟩)
    convert (hf s.log).bind (g := g) fun p => .const _ with ω
    rw [turn]
    split <;> rename_i h <;> simp_all [g, OracleComp.run]
  | q + 1, s => by
    let g : ℕ × List Bool → Ω → List Bool × Record := fun p ω => match p with
      | (t, true :: x) =>
        (turn (f ω) b q ⟨s.log ++ [(x.take b, (H ω (x.take b)).take b)], s.steps + t⟩).run (H ω)
      | (t, w) => (w.tail.take b, ⟨s.log, s.steps + t⟩)
    convert (hf s.log).bind (g := g) ?_ with ω
    · rw [turn]
      split <;> rename_i h <;> simp_all [g, OracleComp.run]
    · rintro ⟨t, _ | ⟨_ | _, x⟩⟩
      · exact .const _
      · exact .const _
      · exact (hH (x.take b)).bind (g := fun y ω => (turn (f ω) b q
          ⟨s.log ++ [(x.take b, y.take b)], s.steps + t⟩).run (H ω)) fun y =>
            observable_turn hH hf b q _

private theorem observable_execute {H : Ω → List Bool → List Bool}
    (hH : ∀ x, Observable fun ω => H ω x) {A B : Ω → Strategy}
    (hA : ∀ m l, Observable fun ω => A ω m l) (hB : ∀ m l, Observable fun ω => B ω m l)
    (a b n : ℕ) : Observable fun ω => (execute (A ω) (B ω) a b n).run (H ω) := by
  have hc : ∀ n, Observable fun ω => (exchange (A ω) (B ω) a b n).run (H ω) := by
    intro n
    induction n with
    | zero => exact .const _
    | succ n ih =>
      refine .run_bind ih fun c => ?_
      split
      · exact .run_bind (observable_turn hH (hA c.transcript) a a c.alice) fun _ => .const _
      · exact .run_bind (observable_turn hH (hB c.transcript) b b c.bob) fun _ => .const _
  exact .run_bind (hc n) fun c =>
    .run_bind (observable_turn hH (hA c.transcript) a a c.alice) fun _ =>
      .run_bind (observable_turn hH (hB c.transcript) b b c.bob) fun _ => .const _

private theorem Party.observable_strategy (P : Party) (κ : ℕ) (m : List (List Bool))
    (l : List (List Bool × List Bool)) : Observable fun r => P.strategy κ r m l := by
  have h : Observable (P.machine.outcome (bitEncode (List.replicate κ true, m, l))) := fun x =>
    P.machine.measurable_outcome _ (show MeasurableSet[⊤] {x} from trivial)
  exact h.bind (g := fun x _ => x.getD (0, [])) fun _ => .const _

private theorem Protocol.observable_run (P : Protocol) (O : RandomOracle Ω) (κ : ℕ) :
    Observable fun p : Ω × (ℤ → Bool) × (ℤ → Bool) => P.run (O.oracle p.1) κ p.2 :=
  observable_execute
    (H := fun p : Ω × (ℤ → Bool) × (ℤ → Bool) => O.oracle p.1)
    (A := fun p => P.alice.strategy κ p.2.1) (B := fun p => P.bob.strategy κ p.2.2)
    (fun x y => measurable_fst (O.measurableSet_oracle x y))
    (fun m l x => (measurable_fst.comp measurable_snd) (P.alice.observable_strategy κ m l x))
    (fun m l x => (measurable_snd.comp measurable_snd) (P.bob.observable_strategy κ m l x))
    (P.alice.budget.eval κ) (P.bob.budget.eval κ) (P.rounds.eval κ)

private theorem Protocol.measurableSet_agree (P : Protocol) (O : RandomOracle Ω) (κ : ℕ) :
    MeasurableSet {p : Ω × (ℤ → Bool) × (ℤ → Bool) |
      (P.run (O.oracle p.1) κ p.2).aliceOutput = (P.run (O.oracle p.1) κ p.2).bobOutput} := by
  simpa using (P.observable_run O κ).bind (g := fun e _ => e.aliceOutput = e.bobOutput)
    (fun e => .const _) True

/-- **The agreement probability averages over the oracle.** For every protocol, every random oracle
$H$ on a measurable space and every security parameter $\kappa$, the probability that $s_A = s_B$
over the independent choice of $H$ and of the two random tapes is the mean, over the choice of $H$,
of the probability that $s_A = s_B$ over the tapes alone with $H$ fixed.

Source: derived here. -/
theorem Protocol.randomAgreementProb_eq_integral (P : Protocol) (O : RandomOracle Ω) (κ : ℕ) :
    P.randomAgreementProb O κ = ∫ ω, P.agreementProb (O.oracle ω) κ ∂O.law := by
  have := O.isProbabilityMeasure_law
  rw [randomAgreementProb, measureReal_def, Measure.prod_apply (P.measurableSet_agree O κ),
    ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left (P.measurableSet_agree O κ)).aemeasurable
  · exact .of_forall fun ω => measure_lt_top _ _

private theorem measurable_evalPMF {H : Ω → List Bool → List Bool}
    (hH : ∀ x, Observable fun ω => H ω x) (w : List Bool) : ∀ c : (WithSample uniformFinFamily
      (OracleSig (List Bool) (List Bool))).FreeM (List Bool), Measurable fun ω =>
        FreeM.evalPMF (withSampleOracle uniformFinFamily fun x => PMF.pure (H ω x)) c w
  | .pure _ => measurable_const
  | .liftBind (.inl i) k => by
    simp only [FreeM.evalPMF, withSampleOracle, PMF.bind_apply]
    exact Measurable.tsum fun y => (measurable_evalPMF hH w (k y)).const_mul _
  | .liftBind (.inr x) k => by
    simp only [FreeM.evalPMF, withSampleOracle, PMF.pure_bind]
    exact (hH x).measurable_bind (g := fun y ω => FreeM.evalPMF
      (withSampleOracle uniformFinFamily fun x => PMF.pure (H ω x)) (k y) w)
        fun y => measurable_evalPMF hH w (k y)

/-- **The guessing probability averages over the oracle.** For every protocol, every eavesdropper,
every random oracle $H$ on a measurable space and every security parameter $\kappa$, the probability
that $s_E = s_B$ over the independent choice of $H$, of the two random tapes and of the
eavesdropper's private draws is the mean, over the choice of $H$, of the probability that
$s_E = s_B$ over the tapes and draws alone with $H$ fixed.

Source: derived here. -/
theorem Protocol.randomGuessProb_eq_integral (P : Protocol) (E : Eavesdropper) (O : RandomOracle Ω)
    (κ : ℕ) : P.randomGuessProb E O κ = ∫ ω, P.guessProb E (O.oracle ω) κ ∂O.law := by
  have := O.isProbabilityMeasure_law
  have hm : Measurable fun p : Ω × (ℤ → Bool) × (ℤ → Bool) => E.guess (O.oracle p.1) κ
      (P.run (O.oracle p.1) κ p.2).transcript (P.run (O.oracle p.1) κ p.2).bobOutput :=
    (P.observable_run O κ).measurable_bind
      (g := fun e p => E.guess (O.oracle p.1) κ e.transcript e.bobOutput) fun e =>
        (measurable_evalPMF O.measurableSet_oracle e.bobOutput (E κ e.transcript)).comp
          measurable_fst
  rw [randomGuessProb, lintegral_prod _ hm.aemeasurable, ← integral_toReal]
  · rfl
  · exact hm.lintegral_prod_right'.aemeasurable
  · refine .of_forall fun ω => (lintegral_mono fun r => PMF.coe_le_one _ _).trans_lt ?_
    simp

end Measurability

end Cslib.Crypto.OracleKeyAgreement
