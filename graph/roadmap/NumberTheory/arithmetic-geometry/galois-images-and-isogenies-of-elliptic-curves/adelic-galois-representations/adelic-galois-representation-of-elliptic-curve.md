# Adelic Galois representation of an elliptic curve

For an elliptic curve $E$ over a field $K$ of characteristic $0$, the continuous action of $G_K = \operatorname{Gal}(\overline{K}/K)$ on the inverse limit of all $N$-torsion subgroups yields the adelic Galois representation $\rho_{E,\infty} \colon G_K \to \mathrm{GL}_2(\widehat{\mathbb{Z}})$.

**Definition (Adelic, $\ell$-adic, and mod-$N$ Galois representations).** Let $K$ be a field of characteristic $0$ with algebraic closure $\overline{K}$ and absolute Galois group $G_K = \operatorname{Gal}(\overline{K}/K)$, and let $E/K$ be an elliptic curve. For every positive integer $N \ge 1$, the $N$-torsion subgroup $E(\overline{K})[N]$ is a free $(\mathbb{Z}/N\mathbb{Z})$-module of rank $2$ with a continuous $G_K$-action. Choosing compatible bases of the finite modules $E(\overline{K})[N]$ across divisibility maps $E(\overline{K})[MN] \xrightarrow{\times M} E(\overline{K})[N]$ identifies the full adelic Tate module

$$
T(E) := \varprojlim_{N \ge 1} E(\overline{K})[N] \cong \prod_{\ell \text{ prime}} T_\ell(E) \cong \widehat{\mathbb{Z}}^2
$$

(where $\widehat{\mathbb{Z}} = \varprojlim_N \mathbb{Z}/N\mathbb{Z} \cong \prod_\ell \mathbb{Z}_\ell$ and $T_\ell(E) = \varprojlim_k E(\overline{K})[\ell^k] \cong \mathbb{Z}_\ell^2$). The induced continuous group homomorphism

$$
\rho_{E, \infty} \colon G_K \longrightarrow \operatorname{Aut}_{\widehat{\mathbb{Z}}}(T(E)) \cong \mathrm{GL}_2(\widehat{\mathbb{Z}})
$$

is the **adelic Galois representation** of $E/K$ (defined up to conjugation in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$). Projecting to the $\ell$-th factor gives the **$\ell$-adic Galois representation** $\rho_{E, \ell^\infty} \colon G_K \to \mathrm{GL}_2(\mathbb{Z}_\ell)$, and reducing modulo $N$ gives the **mod-$N$ Galois representation** $\bar{\rho}_{E, N} \colon G_K \to \mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$. When $K$ is a number field, $\rho_{E,\ell^\infty}$ is unramified at every prime $\mathfrak{p} \nmid \ell$ of good reduction for $E$, with Frobenius trace $a_{\mathfrak{p}}(E) = N(\mathfrak{p}) + 1 - \#\widetilde{E}(k_{\mathfrak{p}})$ and determinant $N(\mathfrak{p})$.

## Depends on

- [The mod-$p$ Galois representation](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [The Tate module of an elliptic curve away from the characteristic is ℤ_ℓ × ℤ_ℓ](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/nonempty-basis-tate-module.md)
- [Néron–Ogg–Shafarevich criterion, easy direction](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/good-reduction-torsion-unramified.md)

## Proof depends on

- [The mod-$p$ Galois representation](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [The Tate module of an elliptic curve away from the characteristic is ℤ_ℓ × ℤ_ℓ](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/nonempty-basis-tate-module.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §1, <https://doi.org/10.1007/BF01405086>.
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106, Springer, 2009, Chapter III, §7, <https://doi.org/10.1007/978-0-387-09494-6>.
