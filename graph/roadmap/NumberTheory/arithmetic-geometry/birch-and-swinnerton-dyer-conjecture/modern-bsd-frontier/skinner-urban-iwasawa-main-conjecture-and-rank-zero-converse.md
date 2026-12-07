# Skinner–Urban Iwasawa main conjecture for GL_2 and rank-zero converse

For an elliptic curve $E/\mathbb{Q}$ and an odd good ordinary prime $p$ with irreducible mod-$p$ Galois representation ramified at a multiplicative prime $q \parallel N_E$, Skinner and Urban prove the cyclotomic Iwasawa main conjecture, the rank-zero converse to Gross–Zagier–Kolyvagin, and (when $\bar{\rho}_{E, p}$ is surjective) the $p$-part of strong BSD in rank zero.

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N_E$, and let $p \ge 3$ be a prime of good ordinary reduction for $E$. Assume that: (i) the residual Galois representation $\bar{\rho}_{E, p}$ of $G_{\mathbb{Q}}$ into $\mathrm{GL}_2(\mathbb{F}_p)$ is irreducible; and (ii) there exists a prime $q \ne p$ with $q \parallel N_E$ at which $\bar{\rho}_{E, p}$ is ramified (for instance, condition (ii) holds whenever some prime $q \parallel N_E$ with $q \ne p$ satisfies $p \nmid v_q(\Delta_{\min}(E))$). Let $\mathbb{Q}_\infty / \mathbb{Q}$ be the cyclotomic $\mathbb{Z}_p$-extension, $\Lambda = \mathbb{Z}_p[[\Gamma]]$ for $\Gamma = \operatorname{Gal}(\mathbb{Q}_\infty / \mathbb{Q})$, $X(E/\mathbb{Q}_\infty)$ the Pontryagin dual of $\operatorname{Sel}_{p^\infty}(E/\mathbb{Q}_\infty)$, and $L_p^{\mathrm{an}}(E) \in \Lambda$ the Mazur–Swinnerton-Dyer $p$-adic $L$-function element. Then:

1. **Cyclotomic Iwasawa main conjecture (Theorem 1 / Theorem 3.6.4):** $X(E/\mathbb{Q}_\infty)$ is a finitely generated torsion $\Lambda$-module whose characteristic ideal equals $(L_p^{\mathrm{an}}(E))$ in $\Lambda \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$; if furthermore the image of the $p$-adic Galois representation $\rho_{E, p}$ contains $\mathrm{SL}_2(\mathbb{Z}_p)$, then the equality holds integrally in $\Lambda$:

$$
\operatorname{char}_\Lambda\bigl(X(E/\mathbb{Q}_\infty)\bigr) = \bigl(L_p^{\mathrm{an}}(E)\bigr).
$$

2. **Rank-zero converse (Theorem 2(b) / Theorem 3.6.11(b)):** if $L(E, 1) = 0$, then the $\mathbb{Z}_p$-corank of $\operatorname{Sel}_{p^\infty}(E/\mathbb{Q})$ is at least $1$; equivalently, if $\operatorname{Sel}_{p^\infty}(E/\mathbb{Q})$ is finite (in particular, if $\operatorname{rk} E(\mathbb{Q}) = 0$ and $\text{Ш}(E/\mathbb{Q})[p^\infty]$ is finite), then $L(E, 1) \ne 0$.

3. **$p$-part of strong BSD in rank zero (Theorem 2(a) / Theorem 3.6.11(a)):** if $L(E, 1) \ne 0$ and $\bar{\rho}_{E, p}$ is surjective (which forces $|E(\mathbb{Q})_{\mathrm{tors}}|_p = 1$), then

$$
v_p\bigl(|\text{Ш}(E/\mathbb{Q})|\bigr) = v_p\left(\frac{L(E, 1)}{\Omega_E} \cdot \frac{1}{\prod_{\ell \mid N_E} c_\ell}\right).
$$

## Expansion

Decompose the proof following Skinner–Urban (2014, *Invent. Math.* 195, 1–277):

- Kato's Euler system theorem proving the divisibility of $\operatorname{char}_\Lambda(X(E/\mathbb{Q}_\infty))$ into $(L_p^{\mathrm{an}}(E))$ in $\Lambda \otimes_{\mathbb{Z}_p} \mathbb{Q}_p$, and integrally in $\Lambda$ when $\rho_{E, p}$ has image containing $\mathrm{SL}_2(\mathbb{Z}_p)$ (Kato 2004, Theorem 17.4);
- construction of $p$-adic families of Klingen Eisenstein series on the unitary group $\mathrm{GU}(2, 2)$ and computation of their constant terms in terms of two-variable $p$-adic $L$-functions (Skinner–Urban §§4–12);
- congruences between Klingen Eisenstein series and cuspidal representations on $\mathrm{GU}(2, 2)$ producing elements of the Selmer group via Ribet's lattice construction, yielding the opposite divisibility of $(L_p^{\mathrm{an}}(E))$ into $\operatorname{char}_\Lambda(X(E/\mathbb{Q}_\infty))$;
- Mazur's control theorem descending from $\mathbb{Q}_\infty$ to $\mathbb{Q}$ to deduce both the rank-zero converse (Theorem 2(b)) and the exact $p$-part of strong BSD (Theorem 2(a)).

## Depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for the Mazur–Swinnerton-Dyer $p$-adic $L$-function element $L_p^{\mathrm{an}}(E) \in \Lambda$
- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $p^\infty$-Selmer group
- [Strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/strong-bsd-conjecture.md), for the strong BSD $p$-part formula

## Proof depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for interpolation of $L(E, 1)/\Omega_E^+$
- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), identifying $E$ with a weight-$2$ newform
- [Néron differential and real period of an elliptic curve over Q](../invariants-and-conjecture/neron-differential-and-real-period.md), for the real period normalization

## Sources

- Christopher Skinner and Eric Urban, [*The Iwasawa Main Conjectures for $\mathrm{GL}_2$*](https://doi.org/10.1007/s00222-013-0448-1), Invent. Math. 195 (2014), 1–277, Theorem 1 (Theorem 3.6.4) and Theorem 2 (Theorem 3.6.11), pp. 2–4.
