# State universality for multi-tape automata is undecidable

For $d\ge 1$, a $d$-tape automaton consists of a finite state set $Q$, finite nonempty alphabets $A_1,\ldots,A_d$, and finitely many transitions $(p,r,(w_1,\ldots,w_d))$ with $p,r\in Q$ and each $w_k$ a nonempty finite word over $A_k$. A tuple of infinite words, one over each $A_k$, is accepted from $q\in Q$ if an infinite sequence of transitions starts at $q$, the destination of each transition is the source of the next, and the successive labels on each tape concatenate to that tape’s infinite word. A state is universal if it accepts every such tuple. No algorithm decides, given an automaton and a specified state, whether the state is universal, even for exactly two tapes and three states.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Prefix Post correspondence is undecidable](prefix-post-correspondence-undecidable.md)

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", Mathematical Foundations of Computer Science 2014 (MFCS 2014), LNCS 8634, Springer, 2014, doi:10.1007/978-3-662-44522-8_30; arXiv:1401.0705v2, Sections 2.1 and 2.3, Theorem 2.5.
