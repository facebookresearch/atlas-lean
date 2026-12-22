# Modular curves attached to open subgroups of GL_2(Z-hat)

For any open subgroup $H \subseteq \mathrm{GL}_2(\widehat{\mathbb{Z}})$ of level $N$ containing $-I$ with $\det(H) = \widehat{\mathbb{Z}}^\times$, the modular curve $X_H$ is a smooth projective geometrically connected curve over $\mathbb{Q}$ whose non-cuspidal $K$-rational points classify elliptic curves $E/K$ (with $j(E) \notin \{0, 1728\}$) having $\rho_{E,\infty}(G_K)$ conjugate into $H$.

**Definition (Modular curve $X_H$ of level $H$).** Let $H \subseteq \mathrm{GL}_2(\widehat{\mathbb{Z}})$ be an open subgroup of level $N \ge 1$ (meaning $H$ is the preimage of a subgroup $\overline{H} \subseteq \mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$) satisfying $-I \in H$ and $\det(H) = \widehat{\mathbb{Z}}^\times$. Let $X(N)$ be the Deligne–Rapoport smooth projective modular curve over $\mathbb{Q}$ compactifying the moduli curve $Y(N)$ of elliptic curves with full level-$N$ structure (which is a fine moduli scheme for $N \ge 3$ and has geometrically disconnected fibers whose connected components are indexed via the Weil pairing over $\mathbb{Q}(\mu_N)$), equipped with its natural action of $\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$ over $\mathbb{Q}$ (taking matrices acting on column vectors as in Deligne–Rapoport IV.3.1). The **modular curve** $X_H$ is the quotient curve

$$
X_H := X(N) / \overline{H},
$$

which is a smooth projective geometrically connected curve over $\mathbb{Q}$ (because $\det(H) = \widehat{\mathbb{Z}}^\times$ acts transitively on the geometric connected components of $X(N)$) equipped with the $j$-invariant morphism $j \colon X_H \to X(1) \cong \mathbb{P}^1_{\mathbb{Q}}$. For any number field $K$ and any elliptic curve $E/K$ with $j(E) \notin \{0, 1728\}$, $j(E)$ lies in $j(Y_H(K))$ (where $Y_H = X_H \setminus \{\text{cusps}\}$) if and only if $\rho_{E, \infty}(G_K)$ is conjugate in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ to a subgroup of $H$.

Key special cases include:

- $X_0(N)$ (where $\overline{H}$ is the upper triangular Borel subgroup mod $N$, classifying cyclic $N$-isogenies);
- $X_1(N)$ (where $\overline{H} = \{\pm\binom{1 \; *}{0 \; *}\}$ mod $N$, classifying elliptic curves with a point of exact order $N$ up to sign);
- $X_{\mathrm{split}}^+(\ell)$ and $X_{\mathrm{ns}}^+(\ell)$ (where $\overline{H}$ is the normalizer of a split or non-split Cartan subgroup in $\mathrm{GL}_2(\mathbb{F}_\ell)$).

## Depends on

- [Adelic Galois representation of an elliptic curve](../adelic-galois-representations/adelic-galois-representation-of-elliptic-curve.md)
- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](../../heegner-points-on-x0-n/complex-points-of-x0-n-as-cyclic-isogenies.md)
- [Congruence subgroup Γ₀(N)](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Congruence subgroup Γ₁(N)](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)

## Proof depends on

- [Adelic Galois representation of an elliptic curve](../adelic-galois-representations/adelic-galois-representation-of-elliptic-curve.md)
- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](../../heegner-points-on-x0-n/complex-points-of-x0-n-as-cyclic-isogenies.md)

## Sources

- Pierre Deligne and Michael Rapoport, *Les schémas de modules de courbes elliptiques*, in *Modular Functions of One Variable II*, Lecture Notes in Mathematics 349, Springer, 1973, Chapter IV, <https://doi.org/10.1007/978-3-540-37855-6_4>.
- Jeremy Rouse and David Zureick-Brown, *Elliptic curves over $\mathbb{Q}$ and $2$-adic images of Galois*, Research in Number Theory 1 (2015), Article 12, §2, <https://doi.org/10.1007/s40993-015-0013-7>.
