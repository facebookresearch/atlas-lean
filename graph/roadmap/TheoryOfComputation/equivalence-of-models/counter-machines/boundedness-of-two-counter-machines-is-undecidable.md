# Boundedness of two-counter machines is undecidable

No algorithm decides whether the counters of a deterministic two-counter machine stay bounded along its execution.

A *deterministic two-counter machine* has two nonnegative counters $C_1, C_2$, a finite set of states and a finite number of transitions, each of one of two forms: "when in state $q_i$, increment $C_k$ and go to $q_j$", or "when in state $q_i$, if $C_k = 0$ then go to $q_l$, otherwise decrement $C_k$ and go to $q_j$". At most one transition applies in each state. The machine starts in state $q_0$ with both counters equal to $0$, and its execution is the resulting finite or infinite run. The *boundedness problem* asks, given such a machine, whether the counters stay bounded along its execution, that is, whether some $B \in \mathbb{N}$ bounds both counters at every configuration of the execution.

**Theorem.** The boundedness problem for deterministic two-counter machines is undecidable.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- É. André, D. Lime, O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022). Numbering of the version read, arXiv:2004.09171v4: Section 2.5, which defines the machine and the boundedness problem and recalls that it is undecidable, citing M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967 (the book could not be opened).
