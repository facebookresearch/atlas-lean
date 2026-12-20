# Small models for the concatenation-free extended straight-line core

Let $\Psi\in\mathrm{SL}_r^e$ be a satisfiable concatenation-free extended straight-line constraint and let $N=|\Psi|$ be its written size, including the automata, transducers, and binary coefficients. There are polynomials $p,q$ such that $\Psi$ has a single satisfying assignment in which each string variable is assigned a word of length at most $2^{p(N)}$ and each integer variable is assigned a natural number of binary length at most $q(N)$.

Both bounds concern that same assignment. The input size is that of the concatenation-free formula, not that of an original formula before the reduction to this core.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)

## Proof depends on

- [Acyclic transducer constraints are PSPACE-complete](../acyclic-transducer-constraints-are-pspace-complete.md) (the solution transducer described in its expansion, as used in Proposition 14, not the PSPACE lower bound).
- [Counter data and terminal tests for the extended straight-line core](monotonic-counter-tests-for-extended-straight-line-constraints.md)
- [Existential Presburger descriptions of monotonic counter reachability](presburger-reachability-for-monotonic-counters.md)
- [True existential Presburger formulas have small witnesses](../../presburger-arithmetic-and-real-addition/small-witnesses-for-existential-presburger-formulas.md)

Apply the small-witness bound to the existential closure of one reachable-configuration disjunct conjoined with the terminal arithmetic conditions. Binary coefficients can be expressed with doubling in the cited source's term syntax; negative coefficients are moved to the other side of the inequality.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.2 Lemma 13 and §5.1.4, including the use there of the bound attributed to Scarpellini's Theorem 6(a).
