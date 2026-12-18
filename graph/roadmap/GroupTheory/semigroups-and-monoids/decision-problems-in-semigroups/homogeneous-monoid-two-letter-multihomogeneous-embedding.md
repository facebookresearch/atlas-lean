# The two-letter encoding embeds the homogeneous monoid into a multihomogeneous monoid

Let $M=\langle A\mid\mathcal R\rangle$ be a finitely presented homogeneous monoid, with the displayed presentation finite and homogeneous, and write $A=\{a_1,\ldots,a_n\}$ with $n\geq1$. A [monoid presentation](semigroup-presentations-and-the-word-problem.md) is homogeneous if each defining relation has sides of equal length, and a monoid is homogeneous if it admits such a presentation. Let $X=\{x,y\}$. Define the map $\phi:A^{*}\to X^{*}$ by

$$
\phi(a_i)=x^{2}y^{i}xy^{n-i+1}
\qquad(1\leq i\leq n).
$$

Extend $\phi$ multiplicatively to words. Set

$$
\mathcal S=\{(\phi(u),\phi(v)):(u,v)\in\mathcal R\},
\qquad
N=\langle X\mid\mathcal S\rangle.
$$

A presentation is multihomogeneous if, for every defining relation and every generator, that generator occurs equally often on both sides of the relation. Then $\langle X\mid\mathcal S\rangle$ is a multihomogeneous presentation, and $\phi$ embeds $M$ into $N$.

## Depends on

- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)

## Proof depends on

None.

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 4.3, proof of Theorem 4.8, the definition of $\phi$ and the assertions citing Cain, Gray and Malheiro, Propositions 5.8 and 5.9; Section 2.1, in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
- Alan J. Cain, Robert Gray and António Malheiro, *On finite complete rewriting systems, finite derivation type, and automaticity for homogeneous monoids*, arXiv:1407.7428v2, https://arxiv.org/abs/1407.7428. Propositions 5.8 and 5.9.
