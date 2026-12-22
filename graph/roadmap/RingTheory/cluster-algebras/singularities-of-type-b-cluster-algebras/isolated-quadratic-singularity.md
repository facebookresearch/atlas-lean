# The singular point of a coefficient-free cluster algebra of type B

Let $K$ be a field of characteristic $p$ (possibly zero), let $n\ge2$, and let $\mathcal A(B_n)$ be the coefficient-free cluster algebra over $K$ of the seed whose exchange matrix $B=(b_{ij})$ has $b_{i,i+1}=1$ and $b_{i+1,i}=-1$ for $1\le i\le n-2$, $b_{n-1,n}=1$, $b_{n,n-1}=-2$, and all other entries $0$ (the type $B_n$ convention of §5.1; with it the acyclic exchange relations end with $x_{n-1}x_{n-1}'=x_n^2+x_{n-2}$ and $x_nx_n'=x_{n-1}+1$). Put $X=\operatorname{Spec}\mathcal A(B_n)$. To specify coordinates, let $P_j=P_j(z_1,\ldots,z_j)$ be the determinant of the $j\times j$ tridiagonal matrix with diagonal $z_1,\ldots,z_j$, both adjacent diagonals equal to $-1$, and zeros elsewhere; put $P_0=1$. The presentation of Lemma 5.1 is

$$
\mathcal A(B_n)\cong K[z_1,\ldots,z_{n-1},u_1,u_2,u_3]/(g_n,h_n),
$$

where

$$
g_n=(u_1u_2-1)u_3-u_1^2-P_{n-2},\qquad h_n=u_1u_2-1-P_{n-1}.
$$

The spectrum $X$ is singular if and only if $p=2$ or $n\equiv3\pmod4$. Whenever it is singular, it has exactly one singular point $x$:

- If $p\ne2$ and $n\equiv3\pmod4$, or if $p=2$ and $n$ is odd, then $x$ is the origin in these coordinates.
- If $p=2$ and $n$ is even, then $z_1=\cdots=z_{n-1}=u_3=0$ and $u_1=u_2=1$ at $x$.

In each case $x$ is an isolated hypersurface singularity of type $A_1$. Here the type refers to the completed local ring at $x$: it is isomorphic to $K[[y_0,\ldots,y_n]]/(q_n)$, where

$$
q_n=\begin{cases}
y_0^2+\displaystyle\sum_{i=1}^{n/2}y_{2i-1}y_{2i},& n\text{ even},\\
\displaystyle\sum_{i=0}^{(n-1)/2}y_{2i}y_{2i+1},& n\text{ odd}.
\end{cases}
$$

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the meaning of the two defining relations in the coordinates of Lemma 5.1 (v2, p. 24).
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md) gives the local criterion for regularity; a singular point of $X$ is one whose local ring is not regular.
- [Completion at a maximal ideal via localization](../../local-rings/adic-and-derived-completion/adic-completion-scalars-inverse-limits-and-local/exists-adic-completion-localization-ring.md) identifies the maximal-ideal completion in the authors' definition of the local $A_1$ type (v2, p. 2).
- [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md) gives the mutation of the seed with the exchange matrix above.
- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) gives the cluster variables that generate $\mathcal A(B_n)$.
- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md) is the class of the exchange matrix $B$.
- [Field](../../../Algebra/rings-and-fields/field.md) is the base $K$ of characteristic $p$.

## Proof depends on

- Lemma 5.1 (v2, p. 24) eliminates variables from the acyclic type-$B_n$ exchange presentation to give the two equations $g_n=h_n=0$ in the displayed coordinates.
- Lemma 3.7 and Proposition 3.8 (v2, pp. 13–15) give the regularity and local quadratic forms of the continuant hypersurfaces used in the characteristic split.
- Proposition 5.2 (v2, pp. 24–25) uses the size-two [Minor Ideal](../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md) of the Jacobian of $(g_n,h_n)$ to locate the exceptional points and reduces the local equations there to the indicated $A_1$ forms; away from the rank drop the [Jacobian criterion for smoothness over a field](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/jacobian-criterion-over-a-field.md) gives regular local rings.

## Expansion

Formalize the characteristic and rank criterion for singularity, the coordinates of the unique point when it exists, and its completed local ring.

## Sources

- Angélica Benito, Eleonore Faber, Hussein Mourtada and Bernd Schober, [*Classification of singularities of cluster algebras of finite type: the case of trivial coefficients*](https://doi.org/10.1017/S0017089522000209), *Glasgow Mathematical Journal* **65** (2023), no. 1, 170–204. Locators for [arXiv:2106.10290v2](https://arxiv.org/abs/2106.10290v2): notation and completed-local-ring convention, p. 2; Theorem A(2), p. 3; Definition 3.1 and continuant results, pp. 12–15; type $B_n$ exchange matrix, §5.1, p. 24; Lemma 5.1 and Proposition 5.2 with proof, pp. 24–25.
