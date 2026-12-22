# Ordinal approximants of a monotone self-map

Given a complete lattice, a monotone self-map $f$ and an initial element $x$, define $a_\gamma$ for ordinals in the universe of the lattice by $a_\gamma=x\mathbin{\vee}\sup_{\delta<\gamma} f(a_\delta)$.

## Idea

If $x\le f(x)$, each successor stage applies $f$ once more, while a limit stage takes the supremum of earlier stages. The sequence is increasing. By the initial ordinal of the successor cardinal of the lattice’s cardinality it has reached the least fixed point above $x$. This uses monotonicity, not preservation of suprema by $f$.

## Statements

- [Ordinal approximants of a monotone self-map (`OrdinalApprox.lfpApprox`)](ordinal-approximants-of-a-monotone-self-map.md).
