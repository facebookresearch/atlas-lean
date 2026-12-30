# Logarithmic higher derivations along an ideal

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $I$ an ideal of $A$. Let $m$ be a positive integer or $\infty$, and let $D=(D_i)_{0\le i\le m}$ be a Hasse–Schmidt derivation of $A$ over $k$ of length $m$. When $m=\infty$, the indices are all nonnegative integers.

The sequence $D$ is **$I$-logarithmic** if

$$D_i(I)\subseteq I\qquad\text{for every index }i.$$

Write $\operatorname{HS}_k(\log I;m)$ for the set of these sequences and $\operatorname{HS}_k(\log I)$ for $\operatorname{HS}_k(\log I;\infty)$. At length one, identifying $(\operatorname{id}_A,\delta)$ with $\delta$ identifies $\operatorname{HS}_k(\log I;1)$ with the set $\operatorname{Der}_k(\log I)$ of $k$-derivations $\delta$ of $A$ such that $\delta(I)\subseteq I$.

For a positive integer $r<m$, the sequence $D$ is **$r$-$I$-logarithmic** if its truncation to length $r$ belongs to $\operatorname{HS}_k(\log I;r)$. This requires $D_i(I)\subseteq I$ for every $0\le i\le r$ and imposes no preservation requirement on the later components. Preservation through index zero is automatic because $D_0=\operatorname{id}_A$.

## Depends on

- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1 (2019), see §1, Definition 1.2, first clause, p. 2, and Notation 1.3, p. 3.
