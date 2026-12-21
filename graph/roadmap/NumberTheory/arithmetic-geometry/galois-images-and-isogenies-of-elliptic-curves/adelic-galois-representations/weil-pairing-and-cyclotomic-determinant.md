# Weil pairing and cyclotomic determinant of the Galois representation

For every elliptic curve $E$ over a field $K$ of characteristic $0$ and every $N \ge 1$, the Weil pairing $e_N \colon E[N] \times E[N] \to \mu_N$ is bilinear, alternating, nondegenerate, and $G_K$-equivariant, forcing $\det \circ \rho_{E,\infty} = \chi_{\mathrm{cyc}} \colon G_K \to \widehat{\mathbb{Z}}^\times$.

**Theorem (Weil pairing and cyclotomic determinant).** Let $E$ be an elliptic curve over a field $K$ of characteristic $0$, and for each integer $N \ge 1$ let $\mu_N \subset \overline{K}^\times$ denote the group of $N$-th roots of unity. There exists a canonical pairing

$$
e_N \colon E(\overline{K})[N] \times E(\overline{K})[N] \longrightarrow \mu_N
$$

satisfying:

1. (**Bilinearity and alternation**) $e_N$ is $\mathbb{Z}/N\mathbb{Z}$-bilinear and alternating ($e_N(P, P) = 1$ for all $P \in E(\overline{K})[N]$);
2. (**Nondegeneracy**) If $e_N(P, Q) = 1$ for all $Q \in E(\overline{K})[N]$, then $P = O$;
3. (**Galois equivariance and compatibility**) For all $\sigma \in G_K$ and $P, Q \in E(\overline{K})[N]$, $e_N(\sigma P, \sigma Q) = \sigma(e_N(P, Q)) = e_N(P, Q)^{\chi_{\mathrm{cyc}, N}(\sigma)}$; moreover, for all $M, N \ge 1$ and $P, Q \in E(\overline{K})[MN]$, $e_{MN}(P, Q)^M = e_N(MP, MQ)$;
4. (**Determinant identity**) Under any choice of basis of $T(E)$, the determinant of the adelic Galois representation equals the adelic cyclotomic character $\chi_{\mathrm{cyc}} \colon G_K \to \widehat{\mathbb{Z}}^\times$:

$$
\det \circ \rho_{E, \infty} = \chi_{\mathrm{cyc}}.
$$

In particular, when $K = \mathbb{Q}$, $\chi_{\mathrm{cyc}}$ is surjective onto $\widehat{\mathbb{Z}}^\times$, so $\det(\rho_{E, \infty}(G_{\mathbb{Q}})) = \widehat{\mathbb{Z}}^\times$; over any number field $K$, $\det(\rho_{E,\infty}(G_K)) = \chi_{\mathrm{cyc}}(G_K)$ has finite index $[K \cap \mathbb{Q}^{\mathrm{cyc}} : \mathbb{Q}]$ in $\widehat{\mathbb{Z}}^\times$.

## Proof sketch

For $P, Q \in E(\overline{K})[N]$, choose rational functions $f_P, g_P \in \overline{K}(E)^\times$ with $\operatorname{div}(f_P) = N(P) - N(O)$ and $[N]^* f_P = g_P^N$, and define $e_N(P, Q) = g_P(X + Q)/g_P(X)$ for any $X$ avoiding the supports (independent of $X$). Galois equivariance follows directly from functoriality of divisors and pullbacks. Choosing a $(\mathbb{Z}/N\mathbb{Z})$-basis $(P_1, P_2)$ of $E(\overline{K})[N]$, $e_N(P_1, P_2)$ is a primitive $N$-th root of unity by nondegeneracy, and for any $\sigma \in G_K$ with matrix $M(\sigma) = \bar{\rho}_{E,N}(\sigma)$, alternation gives $e_N(\sigma P_1, \sigma P_2) = e_N(P_1, P_2)^{\det M(\sigma)}$, while Galois equivariance gives $e_N(P_1, P_2)^{\chi_{\mathrm{cyc},N}(\sigma)}$; hence $\det \bar{\rho}_{E,N}(\sigma) = \chi_{\mathrm{cyc},N}(\sigma)$ in $(\mathbb{Z}/N\mathbb{Z})^\times$. Passing to the inverse limit yields $\det \circ \rho_{E,\infty} = \chi_{\mathrm{cyc}}$.

## Depends on

- [Adelic Galois representation of an elliptic curve](adelic-galois-representation-of-elliptic-curve.md)
- [Determinant character of the mod-$p$ Galois representation](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/gal-det-hom.md)
- [Cyclotomic character and Tate twists](../../../algebraic-number-theory/galois-representations/cyclotomic-character-and-tate-twists.md)

## Proof depends on

- [Adelic Galois representation of an elliptic curve](adelic-galois-representation-of-elliptic-curve.md)
- [Determinant character of the mod-$p$ Galois representation](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/gal-det-hom.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106, Springer, 2009, Chapter III, §8, Proposition 8.1, <https://doi.org/10.1007/978-0-387-09494-6>.
- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §1.1, <https://doi.org/10.1007/BF01405086>.
