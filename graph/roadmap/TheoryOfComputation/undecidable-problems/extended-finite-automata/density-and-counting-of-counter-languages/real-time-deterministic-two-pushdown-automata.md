# Real-time deterministic two-pushdown automata with one reversal each

The machine model of the undecidability results below: a deterministic automaton that reads its input once, one symbol per move, and has two pushdown stores, each of which turns from pushing to popping at most once.

**Definition.** A *one-way real-time deterministic two-pushdown automaton* has a finite control, a one-way read-only input tape and two pushdown stores. Every move reads one input symbol — the machine is *real-time*, so it has no $\lambda$-transitions — and, the machine being deterministic, the move is determined by the state, the input symbol and the top symbols of the two stores; it changes the state and applies one [pushdown action](pushdown-action.md) to each store. The language of the machine is the set of input words on which the run, having read the whole input, ends in a final state; a final state need not halt, and nothing is required of the stores there. The folder's [pushdown acceptor](pushdown-acceptor.md), [pushdown action](pushdown-action.md) and [is reversal bounded](is-reversal-bounded.md) are the nearest definitions in the graph, but they are adaptations: in particular that acceptor accepts by halting, which would make every real-time language prefix-free and break the closure used below.

A store is *$1$-reversal-bounded* if on every computation it changes at most once between increasing and decreasing its height, that is, its [reversal count](reversal-count.md) is at most $1$. The model of interest here has both stores $1$-reversal-bounded.

The corresponding Turing machine model has a one-way read-only input and two $1$-reversal-bounded worktapes: a worktape is $1$-reversal-bounded if its head changes direction at most once on every accepting computation. A $1$-reversal-bounded worktape simulates a $1$-reversal-bounded pushdown store, writing while it moves right and reading back while it moves left.

## Depends on

- [Pushdown Action](pushdown-action.md)
- [Pushdown Acceptor](pushdown-acceptor.md)
- [Is Reversal Bounded](is-reversal-bounded.md)
- [Reversal Count](reversal-count.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Section 2 (the machine models and reversal boundedness) and Section 3 (Construction 8 and Corollaries 9 and 10, where the model is used).
