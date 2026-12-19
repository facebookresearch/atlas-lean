# Bounded recurrent computations with channel insertion errors

Consider a finite control graph with an initial state $s_0$, a finite message alphabet and one unbounded first-in, first-out channel. A write appends a message at the tail; a read removes the specified message at the head. Insertion errors may add messages anywhere before or after a step, preserving the order of all messages already present. The graph is *balanced*: read and write states form two classes, every read goes from a read state to a write state, and every write goes from a write state to a read state.

It is undecidable whether there exist an initial channel word $w$, a bound $N\in\mathbb N$ and an infinite computation from $(s_0,w)$ with insertion errors that visits $s_0$ infinitely often and never contains more than $N$ messages in the channel. Neither $w$ nor $N$ is supplied as part of the input.

## Proof idea

Abdulla, Deneux, Ouaknine, Quaas and Worrell reduce from recurrence in an error-free balanced machine. Alternating reads and writes keep an error-free computation bounded. A bounded computation with insertion errors can insert only finitely many messages, since each pair of ordinary operations has zero net effect on channel length. A recurrent suffix after the last insertion is therefore error-free.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Turing-machine halting](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) (via error-free balanced recurrence).

## Sources

- P. A. Abdulla, J. Deneux, J. Ouaknine, K. Quaas and J. Worrell, [“Universality Analysis for One-Clock Timed Automata”](https://people.mpi-sws.org/~joel/publications/universalityanalysis07abs.html), *Fundamenta Informaticae* 89(4), 2008, §3, definitions of channel machines and recurrent computations and Lemmas 3.1–3.2 in the [authors’ copy](https://user.it.uu.se/~parosh/publications/papers/fi08.pdf).
