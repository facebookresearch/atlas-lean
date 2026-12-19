# Extending a spaced Hasse–Schmidt sequence before the next multiple

**Lemma (Tirado Hernández, §1, Lemma 1.11, p. 4).** Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $m>1$ and $n\ge 1$ integers. Suppose $D=(D_0,\ldots,D_{mn})$ is a Hasse–Schmidt derivation of $A$ over $k$ with $D_j=0$ whenever $1\le j\le mn$ and $m$ does not divide $j$. Appending any $k$-derivations $\delta_1,\ldots,\delta_{m-1}$ as the coefficients in degrees $mn+1,\ldots,(n+1)m-1$ gives an extension of $D$. In particular, appending zeros preserves the vanishing in degrees not divisible by $m$. It also preserves logarithmicity along any ideal $I$ of $A$ that each original coefficient sends into $I$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)

## Proof

Write $E$ for the appended sequence. The product identities through degree $mn$ are unchanged. Fix a new degree $r=mn+a$ with $1\le a<m$. In the product identity at degree $r$, consider a term $E_i(x)E_j(y)$ with $i,j>0$ and $i+j=r$. If both indices are at most $mn$, at least one is not divisible by $m$, since their sum is not divisible by $m$. If one index exceeds $mn$, the other is positive and at most $a-1<m$. In either case one factor is zero. The only remaining terms give $x\delta_a(y)+\delta_a(x)y$, which equals $\delta_a(xy)$ by the derivation rule. Choosing all the new coefficients to be zero gives the stated vanishing and preserves the ideal.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Definition 1.8, p. 3, and Lemma 1.11 and its proof, p. 4. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
