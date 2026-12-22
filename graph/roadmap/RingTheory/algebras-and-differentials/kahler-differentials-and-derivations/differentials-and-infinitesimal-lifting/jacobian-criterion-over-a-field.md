# Jacobian criterion for smoothness over a field

Let $k$ be a field, $S$ a finitely generated $k$-algebra, $X = \operatorname{Spec} S$ and
$\mathfrak q \subset S$ a prime ideal corresponding to $x \in X$. The following are equivalent:

1. $S$ is smooth over $k$ at $\mathfrak q$: some $S_g$ with $g \notin \mathfrak q$ is a
   [smooth](smooth-algebra.md) $k$-algebra;
2. $\dim_{\kappa(\mathfrak q)} \Omega_{S/k} \otimes_S \kappa(\mathfrak q) \le \dim_x X$;
3. $\dim_{\kappa(\mathfrak q)} \Omega_{S/k} \otimes_S \kappa(\mathfrak q) = \dim_x X$.

In that case $S_{\mathfrak q}$ is a [regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md).
Here $\dim_x X$ is the dimension of $X$ at $x$, the minimum of $\dim U$ over open neighbourhoods
$U$ of $x$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: the prime spectrum and the local dimension of a scheme at a point. It also links, under Proof depends on, the results its proof uses that have no page of their own: that a standard smooth algebra has a free module of differentials of rank $n - c$ (Stacks Lemma 10.137.6); the dimension of a relative global complete intersection over a field (used in the proof of Stacks Lemma 10.140.3).

## Depends on

- [Smooth algebra](smooth-algebra.md)
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)
- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md)

## Proof depends on

- [Local structure of smooth and étale algebras](local-structure-of-smooth-and-etale-algebras.md)

## Remarks

- For $S = k[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ the module $\Omega_{S/k} \otimes \kappa(\mathfrak q)$ is the
  cokernel of the Jacobian matrix $(\partial f_j/\partial x_i)$ evaluated at $\mathfrak q$, so the condition is a
  rank condition on that matrix (Stacks Lemmas 10.131.9 and 10.131.14).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.140 (Smooth algebras over fields), Lemma 10.140.3, <https://stacks.math.columbia.edu/tag/00TQ>.
- The Stacks Project, version a04446e (28 July 2026), Section 5.10 (Krull dimension), Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>.
- For the Jacobian matrix: the Stacks Project, version a04446e (28 July 2026), Section 10.131 (Differentials), Lemmas 10.131.9 and
  10.131.14, <https://stacks.math.columbia.edu/tag/00RM>.
