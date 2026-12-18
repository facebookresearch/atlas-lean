# Coverability for Petri nets with reset arcs

Let a finite Petri net with reset arcs have initial marking $m_0$. Each transition $t$ has an
input multiset $I(t)$, an output multiset $O(t)$ and a set $Z(t)$ of places to reset. It is enabled
when the current marking contains $I(t)$. Firing it subtracts $I(t)$, clears the places in $Z(t)$,
and then adds $O(t)$.

Given such a net and a target marking $u$, one can decide whether some finite firing sequence from
$m_0$ reaches a marking $m$ with $m(p)\ge u(p)$ at every place $p$.

## Proof idea

Leuschel and Lehmann use the componentwise order on markings. It is decidable, and one can compute
a finite basis of the upward closure of the one-step predecessors of an upward-closed target given
by a single marking. Their backward algorithm starts from the target, repeatedly adds predecessor
bases until the upward closure stops changing, and tests whether it contains the initial marking.

## Depends on

- [Place/transition Petri nets](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability of coverability for well-structured transition systems](../../../../Logic/temporal-logic/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- P. Ganty and R. Majumdar, [“Algorithmic Verification of Asynchronous Programs”](https://doi.org/10.1145/2160910.2160915), *ACM Transactions on Programming Languages and Systems* 34(1), 2012. [Full version, arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3), §7.3, Definition 7.3 and Theorem 7.4 (reset semantics and coverability, credited to Dufourd, Finkel and Schnoebelen).
- M. Leuschel and H. Lehmann, [“Coverability of Reset Petri Nets and Other Well-Structured Transition Systems by Partial Deduction”](https://stups.hhu-hosting.de/downloads/pdf/LeLe00_53.pdf), Computational Logic 2000, §2, “Coverability Analysis” (componentwise order, effective predecessor bases, and backward coverability for reset nets).
