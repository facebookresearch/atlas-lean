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

- Prove that a relative global complete intersection $k[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ over a field $k$ has dimension $n - c$ at every point of its spectrum (used without proof in The Stacks project authors, 2026, proof of Lemma 10.140.3).
- Prove that for a finite type algebra $S$ over a field $k$, a field extension $K/k$ and a prime of $S_K = K \otimes_k S$ lying over the prime $\mathfrak q$ of $S$, the dimension of $\operatorname{Spec}(S_K)$ at that prime equals the dimension of $\operatorname{Spec}(S)$ at $\mathfrak q$ (The Stacks project authors, 2026, Tag 00P4).
- Prove that for a finite type algebra $S$ over a field and a maximal ideal $\mathfrak m$ of $S$, the dimension of $\operatorname{Spec}(S)$ at $\mathfrak m$ equals $\dim(S_{\mathfrak m})$ (The Stacks project authors, 2026, Tag 00OU).
- Prove that for ring maps $R \to R'$ and $R \to S$, the canonical map $\Omega_{S/R} \otimes_R R' \to \Omega_{S \otimes_R R'/R'}$ is an isomorphism (The Stacks project authors, 2026, Tag 00RV).
- Prove that for a finite type algebra $S$ over an algebraically closed field $k$ and a maximal ideal $\mathfrak m$ of $S$, the following are equivalent: $S_{\mathfrak m}$ is a regular local ring; $\dim_{\kappa(\mathfrak m)} \Omega_{S/k} \otimes_S \kappa(\mathfrak m) \leq \dim(S_{\mathfrak m})$; equality holds; $S$ is smooth over $k$ at $\mathfrak m$ (The Stacks project authors, 2026, Tag 00TS).
- Prove that for a ring map $R \to S$ of finite presentation and a flat ring map $R \to R'$, the set of primes of $R' \otimes_R S$ at which $R' \to R' \otimes_R S$ is smooth is the inverse image of the set of primes of $S$ at which $R \to S$ is smooth (The Stacks project authors, 2026, Tag 00TG).
- Prove that if $R \to S$ is a flat local homomorphism of Noetherian [local rings](../../local-rings/local-rings-and-residue-fields/local-ring.md) and $S$ is regular, then $R$ is regular (The Stacks project authors, 2026, Tag 00OF).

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
- [Nakayama's lemma for finitely generated submodules](../../local-rings/nakayama-lemma.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Remarks

- For $S = k[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ the module $\Omega_{S/k} \otimes \kappa(\mathfrak q)$ is the
  cokernel of the Jacobian matrix $(\partial f_j/\partial x_i)$ evaluated at $\mathfrak q$, so the condition is a
  rank condition on that matrix (Stacks Lemmas 10.131.9 and 10.131.14).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.140 (Smooth algebras over fields), Lemma 10.140.3, <https://stacks.math.columbia.edu/tag/00TQ>.
- The Stacks Project, version a04446e (28 July 2026), Section 5.10 (Krull dimension), Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>.
- For the Jacobian matrix: the Stacks Project, version a04446e (28 July 2026), Section 10.131 (Differentials), Lemmas 10.131.9 and
  10.131.14, <https://stacks.math.columbia.edu/tag/00RM>.
