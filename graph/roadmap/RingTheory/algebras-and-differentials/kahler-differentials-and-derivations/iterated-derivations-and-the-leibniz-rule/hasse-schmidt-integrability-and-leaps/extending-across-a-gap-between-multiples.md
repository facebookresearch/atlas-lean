# Extending a spaced sequence to just before the next multiple

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $I$ an ideal of $A$. Let $m>1$ and $n\ge 1$ be integers. Suppose $D$ is a Hasse–Schmidt derivation of $A$ over $k$ of length $mn$ with $D_j=0$ for every $1\le j\le mn$ not divisible by $m$. Set $L=(n+1)m-1$.

For any $k$-derivations $\delta_1,\ldots,\delta_{m-1}$ of $A$, the sequence $E$ defined by

$$E_j=D_j\quad(0\le j\le mn),\qquad E_{mn+a}=\delta_a\quad(1\le a<m)$$

is a Hasse–Schmidt derivation of length $L$ and an $L$-integral of $D$. In particular, the zero choices produce an integral whose components at indices not divisible by $m$ still vanish. If $D$ is $I$-logarithmic, this zero extension is an $I$-logarithmic $L$-integral.

## Depends on

- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md)

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the product identity at each index. At a new index $mn+a$, two positive old indices with nonzero components cannot sum to $mn+a$ since both are multiples of $m$. If one index is new and the other is positive, the latter is less than $m$ and its component vanishes. The two remaining terms give the ordinary Leibniz rule for $\delta_a$.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1 (2019), see §1, Definition 1.8, p. 3, and Lemma 1.11 and its proof, p. 4.
