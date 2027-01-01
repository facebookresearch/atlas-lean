# The non-halting problem for deterministic two-counter machines is not recursively enumerable

Use the [deterministic two-counter machine with zero tests](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md). Write $\Delta$ for its transition relation $\delta$, $q\Delta$ for the pairs $(\gamma,q')$ with $(q,\gamma,q')\in\Delta$, and $C \vdash C'$ when the configuration $C'$ is a successor of $C$.

A *partial computation* is a finite or infinite sequence $\rho = \rho(0)\rho(1)\cdots$ of configurations that starts at $\rho(0) = (q_0, 0, 0)$, where $q_0$ is the initial state, and has $\rho(0) \vdash \rho(1) \vdash \cdots$. It is a *computation* if it is infinite or its last configuration has no successor. A deterministic machine has exactly one computation. The halting problem asks whether this computation is finite; the non-halting problem asks whether it is infinite.

**Theorem.** The non-halting problem for deterministic two-counter machines is undecidable and in fact not recursively enumerable: no algorithm accepts exactly the deterministic two-counter machines whose computation is infinite.

The halting problem is recursively enumerable, by simulating the machine; so if the non-halting problem were recursively enumerable, halting would be decidable, contradicting the undecidability of halting for two-counter machines.

## Depends on

- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1, p. 22 (two-counter machines, configurations, computations, the halting problem, and the remark that deterministic two-counter machines are Turing powerful, so that the halting problem and its dual, the non-halting problem, are undecidable, and the non-enumerability assertion).
