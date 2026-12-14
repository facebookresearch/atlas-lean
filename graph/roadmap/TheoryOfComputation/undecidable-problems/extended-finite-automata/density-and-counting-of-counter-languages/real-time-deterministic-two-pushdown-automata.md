# Real-time deterministic two-pushdown automata with one reversal each

The machine model of the undecidability results below: a deterministic automaton that reads its input once, one symbol per move, and has two pushdown stores, each of which changes at most once between pushing and popping.

**Definition.** A *one-way real-time deterministic two-pushdown automaton* has a finite control, a one-way read-only input tape and two pushdown stores. Every move reads one input symbol — the machine is *real-time*, so it has no $\lambda$-transitions — and, the machine being deterministic, the move is determined by the state, the input symbol and the top symbols of the two stores; it changes the state and applies one [stack operation](stack-op.md) (keep, push, pop or replace the top symbol) to each store. Since the source takes its pushdown automata from the standard definition, whose moves may push a string, note that one-symbol operations lose no generality: a string can be pushed as a single symbol of a larger store alphabet. The language of the machine is the set of input words on which the run, having read the whole input, ends in a final state. Unlike the [pushdown acceptor](pushdown-acceptor.md), whose accepting states halt (which would make the language of every real-time deterministic machine prefix-free), a final state here need not halt, and nothing is required of the stores there.

A store is *$1$-reversal-bounded* if on every computation it changes at most once between increasing and decreasing its height, that is, its [reversal count](reversal-count.md) is at most $1$. The model of interest here has both stores $1$-reversal-bounded.

## Depends on

- [Stack Op](stack-op.md)
- [Reversal Count](reversal-count.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: page 2 and page 7 (a pushdown is reversal-bounded if the number of switches between increasing and decreasing the size of the store is bounded; page 7 also leaves pushdown automata undefined, referring to the textbook definition of J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979), page 3 (the Turing machine model accepts a word when a run ends in a final state with the input read), and Construction 8 on page 8 (real-time: no $\lambda$-transitions; one-way deterministic two-stack machines).
