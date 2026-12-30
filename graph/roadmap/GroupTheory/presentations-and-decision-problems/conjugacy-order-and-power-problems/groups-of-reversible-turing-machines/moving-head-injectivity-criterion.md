# Injectivity and surjectivity coincide for moving-head machines

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and state set $Q=\{1,\ldots,k\}$. A moving-head machine acts by a finite local rule on configurations $(x,q,h)$ consisting of a tape $x:\mathbb Z^d\to\Sigma$, state $q\in Q$ and head position $h\in\mathbb Z^d$.

For every such machine $T$, injectivity of $T$ on configurations is equivalent to surjectivity of $T$ on configurations. No restriction to alphabets with two or more symbols is needed.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Centering the tape preserves and reflects injectivity and surjectivity](centering-preserves-injectivity-and-surjectivity.md)
- [Injectivity and reversibility for moving-tape machines](moving-tape-injectivity-criterion.md)

## Expansion

Separate the two directions of transfer between moving heads and moving tapes from the criterion on the moving-tape space. In particular, cover the one-symbol alphabet without using an isomorphism between the two monoids.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Remark 2.21, p. 14, using Proposition 2.14, p. 12, and Theorem 2.19, p. 14; Definition 2.1, p. 6.
