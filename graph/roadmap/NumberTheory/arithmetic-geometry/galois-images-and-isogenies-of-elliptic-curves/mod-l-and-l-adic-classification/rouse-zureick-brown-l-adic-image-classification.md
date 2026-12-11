# Classification of 2-adic and l-adic Galois images of elliptic curves over Q

Rouse and Zureick-Brown classified all $2$-adic Galois images $\rho_{E, 2^\infty}(G_{\mathbb{Q}}) \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ of non-CM elliptic curves over $\mathbb{Q}$ into $1208$ conjugacy classes, and Rouse–Sutherland–Zureick-Brown (2022) addressed almost all remaining prime-power subgroups; their Theorem 1.6 lists the cases left open.

**Theorem (Rouse–Zureick-Brown, 2015, Corollary 1.3 — Complete $2$-adic image classification).** Let $E$ be an elliptic curve without complex multiplication over $\mathbb{Q}$, and let $H = \rho_{E, 2^\infty}(G_{\mathbb{Q}}) \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ be the image of its $2$-adic Galois representation. Then:

1. (**Bounded level and index**) The index $[\mathrm{GL}_2(\mathbb{Z}_2) : H]$ divides $64$ or $96$ (in particular is at most $96$), and the level of $H$ (the smallest $2^k$ such that $H$ is the preimage of a subgroup of $\mathrm{GL}_2(\mathbb{Z}/2^k\mathbb{Z})$) divides $32$;
2. (**Complete enumeration**) Up to conjugacy in $\mathrm{GL}_2(\mathbb{Z}_2)$, there are precisely $1208$ open subgroups $H \subseteq \mathrm{GL}_2(\mathbb{Z}_2)$ that occur as $\rho_{E, 2^\infty}(G_{\mathbb{Q}})$ for some non-CM elliptic curve $E/\mathbb{Q}$.

**Theorem (Rouse–Sutherland–Zureick-Brown, 2022, Theorem 1.6).** Let $\ell$ be a prime, let $E/\mathbb{Q}$ be an elliptic curve without complex multiplication, and let $H = \rho_{E, \ell^\infty}(G_{\mathbb{Q}})$. Exactly one of the following holds:

1. the modular curve $X_H$ is isomorphic to $\mathbb{P}^1$ or an elliptic curve of rank $1$, in which case $H$ is identified in Sutherland–Zywina (2017, Corollary 1.6);
2. the modular curve $X_H$ has an exceptional rational point (in the sense of Definition 1.2 of Rouse–Sutherland–Zureick-Brown 2022), and $H$ is listed in Table 1 of that paper;
3. $H$ is conjugate to a subgroup of $N_{\mathrm{ns}}(3^3), N_{\mathrm{ns}}(5^2), N_{\mathrm{ns}}(7^2), N_{\mathrm{ns}}(11^2)$, or $N_{\mathrm{ns}}(\ell)$ for some prime $\ell \ge 19$ (where $N_{\mathrm{ns}}(\ell^k)$ denotes the normalizer of a non-split Cartan subgroup modulo $\ell^k$);
4. $H$ is conjugate to a subgroup of one of the modular-curve groups labeled `49.147.9.1` or `49.196.9.1` in Rouse–Sutherland–Zureick-Brown (2022).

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
