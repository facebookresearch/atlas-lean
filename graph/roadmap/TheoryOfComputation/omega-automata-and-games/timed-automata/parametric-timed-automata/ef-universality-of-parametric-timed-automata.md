# EF-universality of parametric timed automata is undecidable

No algorithm decides whether every parameter valuation lets a parametric timed automaton reach a target location, even
for bounded automata with three parametric clocks and two rational-valued parameters.

**Theorem.** The EF-universality problem is undecidable for bounded PTAs and for PTAs: no algorithm decides, given a PTA
$\mathcal{A}$ (bounded or not) and a set of target locations, whether for every parameter valuation $v$ some run of
$v(\mathcal{A})$ reaches a target location, with PTAs and valuations as in
[parametric timed automata](parametric-timed-automata.md).

The source proves the stronger statement for bounded *integer-points PTAs* (PTAs in which every reachable symbolic state
contains a point with integer clock and parameter values) with at least three parametric clocks and two rational-valued
parameters, a class for which EF-emptiness is decidable. EF-universality is the dual of AG-emptiness.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The increment gadget in the PTA EF-universality reduction](pta-universality-increment-gadget.md)
- [An encodable increment completes with the updated counter values](pta-increment-normal-exit.md)
- [The increment error edge has a non-strict threshold](pta-increment-error-exit.md)
- [Direct error reachability at the initial location of the EF reduction](pta-universality-initial-error-edges.md)

## Expansion

The reduction starts from the undecidability of deciding whether the two counters stay bounded along the deterministic computation from both counters zero. This premise needs a proof source: the proof of Theorem 4.12 invokes Minsky rather than proving the boundedness result.

The increment pages give the gadget and its exit conditions, and the initial-error page handles $a=0$ or $b<1$. Complete the simulation argument for $0<a\le 1$ and $b=1$: verify that initialization produces $(x,y,z)=(0,1,1)$, that the reused zero-test and decrement gadget from Theorem 4.3 preserves the encoding $(0,1-ac_1,1-ac_2)$ at instruction boundaries, and that the construction stops the simulated halting computation at its halting location without the EF-emptiness final gadget. Use these facts to justify that successful instruction traversals follow the machine computation and that departures from the simulation do not create other routes to the error location.

Then establish the whole-run equivalence. If the counters are unbounded, for every remaining valuation a simulation prefix reaches the first increment that would make an encoded clock negative, and that gadget can take the error edge. If $c$ is the maximum counter value of a bounded computation, show that no run reaches the error location at $a=1/(c+1)$ and $b=1$: the direct initial edges are disabled, and all simulated increments stay strictly below the non-strict error threshold, at which equality would also enable the error edge when its other guard is satisfied. Finally, verify the integer-point property for all reachable symbolic states, including those reached by the initial and increment error edges, and justify the use of Lemma 3.4 to obtain integer clock coordinates from integer parameter coordinates where needed.

## Sources

- É. André, D. Lime, O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022). Numbering of the version read, arXiv:2004.09171v4: Theorem 4.12 (bounded integer-points PTAs) and Corollary 4.13 (integer-points PTAs, bounded PTAs and PTAs).
