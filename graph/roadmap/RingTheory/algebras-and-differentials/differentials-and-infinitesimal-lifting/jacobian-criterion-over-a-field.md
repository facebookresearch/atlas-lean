# Jacobian criterion for smoothness over a field

Let $k$ be a field, $S$ a finitely generated $k$-algebra, $X = \operatorname{Spec} S$ and
$\mathfrak q \subset S$ a prime ideal corresponding to $x \in X$. The following are equivalent:

1. $S$ is smooth over $k$ at $\mathfrak q$: some $S_g$ with $g \notin \mathfrak q$ is a
   [smooth](smooth-algebra.md) $k$-algebra;
2. $\dim_{\kappa(\mathfrak q)} \Omega_{S/k} \otimes_S \kappa(\mathfrak q) \le \dim_x X$;
3. $\dim_{\kappa(\mathfrak q)} \Omega_{S/k} \otimes_S \kappa(\mathfrak q) = \dim_x X$.

In that case $S_{\mathfrak q}$ is a [regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md).
Here $\dim_x X$ is the dimension of $X$ at $x$, the minimum of $\dim U$ over open neighbourhoods
$U$ of $x$.

## Expansion

Following Lemma 10.140.3 (Tag 00TT), (1) implies (3): smoothness at $\mathfrak q$ gives $g \notin \mathfrak q$ with $S_g$ standard smooth (Tag 00TA), a standard smooth algebra has free differentials of rank $n - c$ (Tag 00T7), and a relative global complete intersection over a field has dimension $n - c$ (Tag 00SP). The proof then shows (2) implies (1) and that $S_{\mathfrak q}$ is regular, using Nakayama (Tag 00DV) to bound the number of generators of $\Omega_{S/k}$ by $\dim_x X$, base change to an algebraically closed field, and Tags 00P4, 00OU, 00RV, 00TS, 00TG and 00OF, which have no pages.

## Depends on

- [Smooth algebra](smooth-algebra.md)
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [Finitely generated algebra](../finitely-generated-algebra.md)
- [Spectrum of a ring](spectrum-of-a-ring.md)
- [Krull dimension at a point](krull-dimension-at-a-point.md)

## Proof depends on

- [Local structure of smooth and étale algebras](local-structure-of-smooth-and-etale-algebras.md)
- [Differentials of a standard smooth algebra](differentials-of-a-standard-smooth-algebra.md)
- [Relative global complete intersection](relative-global-complete-intersection.md)

## Remarks

- For $S = k[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ the module $\Omega_{S/k} \otimes \kappa(\mathfrak q)$ is the
  cokernel of the Jacobian matrix $(\partial f_j/\partial x_i)$ evaluated at $\mathfrak q$, so the condition is a
  rank condition on that matrix (Stacks Lemmas 10.131.9 and 10.131.14).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.140 (Smooth algebras over fields), Lemma 10.140.3, <https://stacks.math.columbia.edu/tag/00TQ>.
- The Stacks Project, version a04446e (28 July 2026), Section 5.10 (Krull dimension), Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>.
- For the Jacobian matrix: the Stacks Project, version a04446e (28 July 2026), Section 10.131 (Differentials), Lemmas 10.131.9 and
  10.131.14, <https://stacks.math.columbia.edu/tag/00RM>.
