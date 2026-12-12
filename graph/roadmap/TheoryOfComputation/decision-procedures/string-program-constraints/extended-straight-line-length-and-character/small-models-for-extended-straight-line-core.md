# Small models for the concatenation-free extended straight-line core

Let $\Psi\in\mathrm{SL}_r^e$ be a satisfiable concatenation-free extended straight-line constraint and let $N=|\Psi|$ be its written size, including the automata, transducers, and binary coefficients. There are polynomials $p,q$ such that $\Psi$ has a single satisfying assignment in which each string variable is assigned a word of length at most $2^{p(N)}$ and each integer variable is assigned a natural number of binary length at most $q(N)$.

Both bounds concern that same assignment. The input size is that of the concatenation-free formula, not that of an original formula before the reduction to this core.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)

## Proof depends on

- [Acyclic transducer constraints are PSPACE-complete](../acyclic-transducer-constraints-are-pspace-complete.md) (the solution transducer described in its expansion, as used in Proposition 14, not the PSPACE lower bound).
- [Counter data and terminal tests for the extended straight-line core](monotonic-counter-tests-for-extended-straight-line-constraints.md)
- [Existential Presburger descriptions of monotonic counter reachability](presburger-reachability-for-monotonic-counters.md)

The proof also uses the small-solution bound for existential Presburger formulas quoted in §5.1.4: for a satisfiable formula of size $s$ with $c$ variables, there is a solution whose numbers have bit-length polynomial in $s+c$. The bound is applied to a reachable-configuration disjunct together with the terminal arithmetic conditions.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.2 Lemma 13 and §5.1.4, including the use there of the bound attributed to Scarpellini's Theorem 6(a).
