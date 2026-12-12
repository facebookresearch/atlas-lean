# Boundedness of two-counter machines is undecidable

No algorithm decides, given a deterministic two-counter machine, whether its counter values stay bounded along its computation.

A *deterministic two-counter machine* has two counters $C_1, C_2$ over $\mathbb{N}$, finitely many states and finitely many transitions of the forms "in state $q_i$, increment $C_k$ and go to $q_j$" and "in state $q_i$, if $C_k = 0$ go to $q_l$, otherwise decrement $C_k$ and go to $q_j$", as for [two-register Minsky programs](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md); it starts in a state $q_0$ with both counters $0$. The *boundedness problem* asks, given such a machine, whether the values of the counters stay bounded along its computation. This problem is undecidable.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); numbering of the version read, arXiv:2004.09171v4: Section 2.5 ("The boundedness problem asks whether the counters stay bounded or not along the execution of the machine. Both problems are known to be undecidable [Min67]"), where [Min67] is M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967 (not read here).
