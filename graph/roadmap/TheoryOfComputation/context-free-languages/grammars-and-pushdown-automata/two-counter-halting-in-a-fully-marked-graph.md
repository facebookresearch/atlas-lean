# Two-counter halting in one fully marked pushdown graph

There is a fixed deterministic real-time pushdown automaton $\mathcal P$ and an effective construction taking a two-counter machine $M$ with zero tests to an MSO sentence $\varphi_M$ such that

$$
\widetilde G_{\mathcal P}\models\varphi_M
\quad\Longleftrightarrow\quad
M\text{ halts from its initial configuration.}
$$

Here $\widetilde G_{\mathcal P}$ marks every edge that decreases the distance to a final configuration. Take $M$ to be a deterministic two-register Minsky program. Its counters range over $\mathbb N$ and start at zero at the initial instruction label. Each instruction either increments one counter and jumps, or tests one counter: if it is positive, decrement it and take the positive branch; if it is zero, take the zero branch without changing either counter. The other counter never changes in that instruction. Halting means reaching a label with no instruction. The input program changes the sentence, not the graph.

## Proof sketch

The sentence follows a finite run, representing the instruction labels in MSO and reading counter updates from pushes of stack triples. At a conditional instruction testing counter $i$, the unary zero test $Z_i$ selects the zero branch, with a push that leaves both encoded counters unchanged. Its negation selects the positive branch, with a push that subtracts one from counter $i$ only. Thus a decrement is never simulated at zero. The sentence asks whether such a run reaches a halting label.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Full shortest-path marking](full-shortest-path-marking.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

- [Two counters encoded by a stack of triples](two-counters-encoded-by-a-stack-of-triples.md)
- [Zero tests in a fully marked pushdown graph](zero-tests-in-a-fully-marked-pushdown-graph.md)

## Sources

- F. Wolter and M. Zakharyaschev, [“Undecidability of the unification and admissibility problems for modal and description logics”](https://doi.org/10.1145/1380572.1380574), *ACM Transactions on Computational Logic* 9(4) (2008), article 25; [authors' manuscript](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, pp. 4–5 (the deterministic two-register instruction convention).

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §3, proof of Theorem 2, pp. 6–8 (quantifier order, counter updates and halting-run sentence).
