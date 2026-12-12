# Approximating circuits transfer between fields of the same characteristic

Let $F$ and $K$ be fields of the same characteristic $p$, with $K$ algebraically closed, let $q$ be a polynomial with integer coefficients in a set of variables, and let $q_F$ and $q_K$ be its images over $F$ and $K$. If $q_F$ has an [approximating circuit](../exact-algebraic-complexity/gate-lists-for-polynomial-families.md) with at most $s$ gates, then there is an exact circuit with at most $s$ gates over the ring $K[\varepsilon, \varepsilon^{-1}]$ of Laurent polynomials (gates as on that page, with scalars from this ring) computing a polynomial $P$ such that, for every monomial, the coefficient of $\varepsilon^i$ in its coefficient in $P$ is zero for $i < 0$, and the coefficient of $\varepsilon^0$ is the corresponding coefficient of $q_K$.

## Depends on

- [Gate-list circuits for polynomial families](../exact-algebraic-complexity/gate-lists-for-polynomial-families.md)

## Proof depends on

- [Truncating Laurent-series constants](truncating-laurent-series-constants.md)

## Sources

- Anthropic, [`Paper.lem_transfer_approx`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L38-L72), at commit `11b6c7e3c927` of the anthropics/formal-math repository; its docstring says "the constants are cut off, and the argument of Lemma lem:transfer is applied to their coefficients", and the file's variables take the target field algebraically closed ([`Transfer.lean`, line 16](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L16)). The proof of `Solution.mainTheoremApprox` uses it, through `thm_approx`. The repository's [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md) documents the check: `lake build`, an axiom printout that should name only `propext`, `Classical.choice` and `Quot.sound`, and a Comparator run against [`Challenge.lean`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean) re-checked by a second kernel.
