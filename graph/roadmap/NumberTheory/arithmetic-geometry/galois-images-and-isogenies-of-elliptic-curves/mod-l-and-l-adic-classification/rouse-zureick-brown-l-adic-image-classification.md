# 2-adic image classification and l-adic image theorem of Rouse–Sutherland–Zureick-Brown

Rouse and Zureick-Brown classified all $2$-adic Galois images $\rho_{E, 2^\infty}(G_{\mathbb{Q}}) \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ of non-CM elliptic curves over $\mathbb{Q}$ into $1208$ conjugacy classes, and Rouse–Sutherland–Zureick-Brown (2022, Theorem 1.6) determined all remaining prime-power images outside an explicit finite set of unresolved families.

**Theorem (Rouse–Zureick-Brown, 2015, Corollary 1.3 — Complete $2$-adic image classification).** Let $E$ be an elliptic curve without complex multiplication over $\mathbb{Q}$, and let $H = \rho_{E, 2^\infty}(G_{\mathbb{Q}}) \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ be the image of its $2$-adic Galois representation. Then:

1. (**Bounded level and index**) The index $[\mathrm{GL}_2(\mathbb{Z}_2) : H]$ divides $64$ or $96$ (in particular is at most $96$), and the level of $H$ (the smallest $2^k$ such that $H$ is the preimage of a subgroup of $\mathrm{GL}_2(\mathbb{Z}/2^k\mathbb{Z})$) divides $32$;
2. (**Complete enumeration**) Up to conjugacy in $\mathrm{GL}_2(\mathbb{Z}_2)$, there are precisely $1208$ open subgroups $H \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ that occur as $\rho_{E, 2^\infty}(G_{\mathbb{Q}})$ for some non-CM elliptic curve $E/\mathbb{Q}$.

**Theorem (Rouse–Sutherland–Zureick-Brown, 2022, Theorem 1.6 — Prime-power $\ell$-adic images).** For any prime $\ell$ and any non-CM elliptic curve $E/\mathbb{Q}$, the $\ell$-adic Galois image $H = \rho_{E, \ell^\infty}(G_{\mathbb{Q}}) \subseteq \mathrm{GL}_2(\mathbb{Z}_\ell)$ falls into exactly one of four mutually exclusive cases:

1. $X_H$ has infinitely many rational points (being $\mathbb{Q}$-isomorphic to $\mathbb{P}^1$ or a rank-$1$ elliptic curve), with $H$ appearing in the classification of Sutherland–Zywina (2017, Corollary 1.6);
2. $X_H(\mathbb{Q})$ contains an exceptional rational point (Rouse–Sutherland–Zureick-Brown 2022, Definition 1.2) and $H$ appears in Table 1 of Rouse–Sutherland–Zureick-Brown (2022);
3. $H$ is conjugate in $\mathrm{GL}_2(\mathbb{Z}_\ell)$ to a subgroup of $N_{\mathrm{ns}}(3^3)$, $N_{\mathrm{ns}}(5^2)$, $N_{\mathrm{ns}}(7^2)$, $N_{\mathrm{ns}}(11^2)$, or $N_{\mathrm{ns}}(\ell)$ for a prime $\ell \ge 19$ (where $N_{\mathrm{ns}}(\ell^k)$ is the preimage in $\mathrm{GL}_2(\mathbb{Z}_\ell)$ of the normalizer of a non-split Cartan subgroup modulo $\ell^k$);
4. $H$ is conjugate to a subgroup of either `49.147.9.1` or `49.196.9.1` in the labeling of Rouse–Sutherland–Zureick-Brown (2022).

*(Statement adapted from Rouse–Sutherland–Zureick-Brown, 2022, Theorem 1.6, published in Forum of Mathematics, Sigma under CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>.)*

## Expansion

Key sub-nodes for decomposing these classifications include:

- tree enumeration of maximal open subgroups $H \subset \mathrm{GL}_2(\mathbb{Z}_\ell)$ with $\det(H) = \mathbb{Z}_\ell^\times$ and containing an element representing complex conjugation;
- computation of genus and explicit plane/canonical models of $X_H$ for low-level $2$-adic and $\ell$-adic modular curves;
- determination of $X_H(\mathbb{Q})$ via elliptic-curve Chabauty, covering collections, and quadratic Chabauty.

## Depends on

- [Serre's open-image theorem](../adelic-galois-representations/serre-open-image-theorem.md)
- [Modular curves attached to open subgroups of GL_2(Z-hat)](modular-curves-for-open-subgroups.md)
- [Serre's uniformity question and eliminated subgroup types](serre-uniformity-question.md)

## Proof depends on

- [Modular curves attached to open subgroups of GL_2(Z-hat)](modular-curves-for-open-subgroups.md)
- [Serre's uniformity question and eliminated subgroup types](serre-uniformity-question.md)

## Sources

- Jeremy Rouse and David Zureick-Brown, *Elliptic curves over $\mathbb{Q}$ and $2$-adic images of Galois*, Research in Number Theory 1 (2015), Article 12, Corollary 1.3, <https://doi.org/10.1007/s40993-015-0013-7>.
- Jeremy Rouse, Andrew V. Sutherland, and David Zureick-Brown, *$\ell$-adic images of Galois for elliptic curves over $\mathbb{Q}$*, Forum of Mathematics, Sigma 10 (2022), e62, Theorem 1.6, <https://doi.org/10.1017/fms.2022.38>.
- Andrew V. Sutherland and David Zywina, *Modular curves of prime-power level with infinitely many rational points*, Algebra & Number Theory 11 (2017), no. 5, 1199–1229, Corollary 1.6, <https://doi.org/10.2140/ant.2017.11.1199>.
