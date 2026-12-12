# The non-halting problem for deterministic two-counter machines is not recursively enumerable

A *two-counter machine* is a triple $\mathcal{M} = (Q, q_0, \Delta)$ with a finite set $Q$ of states, an initial state $q_0 \in Q$ and a set of transitions $\Delta \subseteq Q \times \Gamma \times Q$, where the instruction set is $\Gamma = \{\mathrm{inc}(j), \mathrm{dec}(j), \mathrm{zero}(j) : j = 1, 2\}$: a counter can be incremented, decremented or tested for zero. For $q \in Q$ write $q\Delta$ for the set of all $(\gamma, q')$ with $(q, \gamma, q') \in \Delta$. The machine is *deterministic* if for each $q \in Q$ either $q\Delta = \emptyset$, or $q\Delta = \{(\mathrm{inc}(j), q')\}$ for some $j \in \{1, 2\}$ and $q' \in Q$, or $q\Delta = \{(\mathrm{zero}(j), q_1), (\mathrm{dec}(j), q_2)\}$ for some $j \in \{1, 2\}$ and $q_1, q_2 \in Q$.

A *configuration* of $\mathcal{M}$ is a triple $C = (q, i_1, i_2) \in Q \times \mathbb{N} \times \mathbb{N}$, the current state and the values of the two counters. A configuration $C' = (q', i_1', i_2')$ is a *successor* of $C = (q, i_1, i_2)$, written $C \vdash C'$, if there is a matching transition $(q, \gamma, q') \in \Delta$: for $\gamma = \mathrm{inc}(1)$, $(i_1', i_2') = (i_1 + 1, i_2)$; for $\gamma = \mathrm{dec}(1)$, $(i_1', i_2') = (i_1 - 1, i_2)$ (so $i_1 \ge 1$); for $\gamma = \mathrm{zero}(1)$, $i_1 = 0$ and $(i_1', i_2') = (i_1, i_2)$; and symmetrically for counter $2$. A *partial computation* is a sequence $\rho = \rho(0)\rho(1)\cdots$ of configurations with $\rho(0) = (q_0, 0, 0)$ and $\rho(0) \vdash \rho(1) \vdash \cdots$. It is a *computation* of $\mathcal{M}$ if it is infinite or ends in a configuration that has no successor. Each deterministic two-counter machine has a unique computation. The *halting problem* asks, given a deterministic two-counter machine, whether its computation is finite; the *non-halting problem* asks whether it is infinite.

**Theorem.** The non-halting problem for deterministic two-counter machines is undecidable and in fact not recursively enumerable: no algorithm accepts exactly the deterministic two-counter machines whose computation is infinite.

The halting problem is recursively enumerable, by simulating the machine; so if the non-halting problem were recursively enumerable, halting would be decidable, contradicting the undecidability of halting for two-counter machines.

## Depends on

- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1, p. 22 (two-counter machines, configurations, computations, the halting problem, and the remark that deterministic two-counter machines are Turing powerful, so that the halting problem and its dual, the non-halting problem, are undecidable, and that "In fact, the non-halting problem for deterministic two-counter machines is not recursively enumerable").
