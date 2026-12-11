# From a fixed last tile to a synchronizable matrix set

Let $\mathbb K$ be a semiring with the semigroup of binary words embedded in its multiplication. Given $k\geq 1$ pairs $(u_i,v_i)$ of nonempty binary words with distinguished tile $1$, form the set of $2\times2$ matrices over $\mathbb K$

$$
\mathcal M=\{A(u_i,v_i):1\leq i\leq k\}\cup\{B(u_1,v_1)\}.
$$

The set $\mathcal M$ is synchronizable if and only if the correspondence instance has a solution ending with tile $1$.

## Depends on

- [Embedding binary words in the multiplication of a semiring](binary-word-semigroup-embedding.md)
- [The Post correspondence problem with a fixed last tile](fixed-last-tile-correspondence.md)
- [Two transition matrices for a pair of binary words](word-pair-transition-matrices.md)
- [Synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)

## Proof depends on

- [Multiplication of diagonal word-pair matrices](diagonal-word-matrix-product.md)
- [Synchronization test for the two word-pair matrices](word-pair-matrix-synchronization-test.md)
- [Right multiples of a first-column word matrix](right-multiples-of-first-column-word-matrices.md)

## Sources

- S. Iván, [“Synchronizing weighted automata”](https://doi.org/10.4204/EPTCS.151.21), AFL 2014, *EPTCS* 151, pp. 301–313, §4.2, proof of Proposition 5, p. 307: the displayed reduction from FPCP to synchronization.
