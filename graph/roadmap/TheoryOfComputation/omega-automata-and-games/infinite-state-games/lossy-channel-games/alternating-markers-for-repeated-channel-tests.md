# Testing for unbounded channel lengths with alternating reset markers

Let $L$ be a finite control system with one unbounded FIFO channel over
a finite alphabet $M$. Its rules are sends to the tail, receives of a
specified head letter and internal moves. Start at location $q$ with
an empty channel. In the **source system**, individual messages may
also be deleted anywhere at any time. Call the reachable lengths
unbounded if for every integer $n\ge1$ some finite execution ends with
at least $n$ messages.

Fix a rational $0<\tau<1$. Construct a probabilistic system with two
copies of the control graph, indexed by $i\in\{0,1\}$, and two distinct
fresh letters $z_0,z_1$. Start in copy $0$ at $q$ with an empty channel.
In each copy retain the original rules, but not the separate deletion
steps. Add three locations $B_i,D_i,C_i$ per copy and these rules:

- From every original location in copy $i$, allow an internal move to
  $B_i$ or to $C_i$.
- At $B_i$, allow a receive of any specified letter of $M$ to $C_i$
  and an internal move to $D_i$. The only move from $D_i$ is internal
  to $C_i$.
- At $C_i$, allow a loop sending $z_i$ and loops receiving each letter
  other than $z_i$. Receiving $z_i$ takes control to $q$ in copy $1-i$.

These are all the added rules. After every rule, each message present
is deleted independently with probability $\tau$, with fresh losses at
each step. A deterministic scheduler observes the full configuration
history and must choose an enabled rule. Write $B=\{B_0,B_1\}$ and let
$A$ consist of all locations except $D_0,D_1$.

The reachable lengths of $L$ are unbounded if and only if some scheduler
in the constructed system gives probability one to visiting $B$
infinitely often while eventually staying in $A$.

## Depends on

- [Lossy channel systems](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md), for the source executions.
- [Qualitative objectives for probabilistic lossy channels](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/qualitative-objectives-for-probabilistic-lossy.md), for the target scheduling and loss model.

## Proof depends on

- [Powers of a real number of absolute value less than one](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-sequence-limit.md)
- [Convergence of a real geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [First Borel–Cantelli lemma](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Distinguish the reset invariant for arbitrary schedulers from the
almost-sure return with an empty channel under a chosen scheduler.
For the bounded case, count only letters in $M$, not leftover markers.

## Sources

This two-marker reduction is derived here. The objective and the use of
channel boundedness are from the problem studied by C. Baier, N. Bertrand
and P. Schnoebelen, *Verifying nondeterministic probabilistic channel
systems against ω-regular linear-time properties*, doi:10.1145/1297658.1297663.
