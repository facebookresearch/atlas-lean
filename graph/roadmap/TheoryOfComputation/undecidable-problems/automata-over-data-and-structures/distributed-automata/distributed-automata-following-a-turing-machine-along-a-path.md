# A distributed automaton that follows a Turing machine along a directed path

From a deterministic single-tape Turing machine $M$, with a tape that is infinite in both directions, and an input word $w$ one can compute a [distributed automaton](distributed-automata.md) $\mathcal A_{M,w}$ over $1$-relational graphs with a one-letter labeling alphabet such that, for every $k\ge1$, the following are equivalent:

1. $\mathcal A_{M,w}$ accepts the directed path with $k$ nodes, whose distinguished node is its last node;
2. $M$ halts on $w$ after at most $k-1$ steps.

In particular $\mathcal A_{M,w}$ accepts some directed path if and only if $M$ halts on $w$.

## Depends on

- [Distributed automata](distributed-automata.md)
- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Expansion

Compare the automaton with the one in the cited proof sketch, which starts from the empty tape. The proof exchanges space and time: the $i$-th node of the path shows the configuration after $i-1$ steps, one pair of cells in each round.

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; in the numbering of arXiv:1705.02609v2, Theorem 5 and its proof sketch, Section 5 (not read; unverified), for the idea of exchanging space and time.
- The construction and the equivalence in this form are derived here.
