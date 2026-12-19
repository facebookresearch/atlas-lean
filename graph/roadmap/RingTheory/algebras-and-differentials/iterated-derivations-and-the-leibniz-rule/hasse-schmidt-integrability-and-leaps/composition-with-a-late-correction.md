# Coefficients after a Hasse–Schmidt correction that vanishes at low degrees

**Lemma (Tirado Hernández, §1.1, Lemma 1.16).** Let $k$ be a commutative ring and $A$ a commutative $k$-algebra. Take integers $e>1$, $i\geq 1$, and $n\geq ie$, and let $D$ and $E$ be length-$n$ Hasse–Schmidt derivations of $A$ over $k$. Define $\ell(D;e)$ as the least integer $h\geq 0$ for which $D_{he+a}\neq 0$ for some $1\leq a<e$ with $he+a\leq n$. If there is no such $h$, set $\ell(D;e)=\lceil n/e\rceil$. Suppose $\ell(D;e)=i$ and $E_j=0$ for every $1\leq j\leq ie$. Then the coefficients of $D\circ E$ in the indicated ranges are

$$
(D\circ E)_j=
\begin{cases}
D_j & \text{if }0\leq j\leq ie,\\
D_j+E_j & \text{if }ie<j\leq \min\{n,ie+e-1\}.
\end{cases}
$$

In degree $j\leq ie$, only the term with $E_0$ survives in the composition sum. In the second range, any term $D_{j-v}\circ E_v$ with $0<v<j$ vanishes: either $v\leq ie$, so $E_v=0$, or $0<j-v<e$, so $D_{j-v}=0$ by $\ell(D;e)\geq 1$. The terms with $v=0$ and $v=j$ give the stated sum.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Series maps and the group law for higher derivations](composition.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, p. 3, Definition 1.8, and §1.1, pp. 5–6, Lemma 1.16 and its proof. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
