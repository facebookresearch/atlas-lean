# Existential Presburger descriptions of monotonic counter reachability

Let a monotonic counter machine have $n$ control states and $k$ natural-valued counters. Fix a control state $q$, and consider the vectors in $\mathbb{N}^k$ reachable at $q$ from the initial state with all counters zero. This set is defined by a finite disjunction of existential Presburger formulas. Each disjunct has size polynomial in $k+\log n$ with binary coefficients and uses $O(k)$ variables, including its free counter variables. The size bound is per disjunct, not for the whole disjunction.

## Depends on

- [Monotonic counter machines](monotonic-counter-machines.md)
- [Existential Presburger arithmetic instance](../../../np-completeness/number-and-packing-problems/algebraic-and-number-theoretic-problems/existential-presburger-arithmetic/existential-presburger-arithmetic-instan.md) (linear inequalities and Boolean combinations).

## Proof depends on

The bound uses the quantitative normal form for Parikh images of finite automata in the cited thesis, not only their semilinearity: each linear component has at most as many period vectors as there are letters, and binary coefficients have length logarithmic in the state count for fixed alphabet size. The theorem and its proof also bound how the coefficient lengths and number of periods depend on alphabet size.

## Sources

- A. W. To, [*Model Checking Infinite-State Systems: Generic and Specific Approaches*](https://anthonywlin.github.io/papers/phdthesis.pdf), PhD thesis, University of Edinburgh, 2010. Theorem 7.3.1 and its proof give the finite-automaton normal form with at most $k$ generators and bounds on the entries; Fact 7.4.6 converts linear components to existential Presburger formulas. Propositions 7.5.2 and 7.5.5 apply the construction to reversal-bounded counters. In the monotonic case only the zero/positive status of each counter is needed in the finite control; the word records its increments.
- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.4 Proposition 16 (the exact per-disjunct bound for monotonic machines, and its use for the extended straight-line core).
