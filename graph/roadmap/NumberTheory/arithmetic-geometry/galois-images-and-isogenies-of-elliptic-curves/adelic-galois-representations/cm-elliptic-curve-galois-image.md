# Galois image of an elliptic curve with complex multiplication

When an elliptic curve $E$ over a number field $K$ has complex multiplication by an order $\mathcal{O}$ in an imaginary quadratic field $F$, the adelic Galois image of $G_{KF}$ is an open abelian subgroup of $(\mathcal{O} \otimes_{\mathbb{Z}} \widehat{\mathbb{Z}})^\times$, and the image of $G_K$ lies inside the normalizer of a Cartan subgroup of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ with infinite index.

**Theorem (Deuring–Serre — CM Galois image).** Let $K$ be a number field and let $E/K$ be an elliptic curve with complex multiplication over $\overline{K}$ by an order $\mathcal{O} \subseteq \mathcal{O}_F$ in an imaginary quadratic field $F$. Let $L = K F$ be the compositum over which all endomorphisms of $E$ are defined (so $[L : K] \in \{1, 2\}$). Then:

1. (**Abelian open image over $L$**) The action of $G_L$ on $T(E)$ commutes with $\mathcal{O} \otimes_{\mathbb{Z}} \widehat{\mathbb{Z}}$; since $T(E)$ is a free $(\mathcal{O} \otimes_{\mathbb{Z}} \widehat{\mathbb{Z}})$-module of rank $1$, $\rho_{E, \infty}(G_L)$ is an open (finite-index) subgroup of the abelian Cartan subgroup

$$
C_{\mathcal{O}}(\widehat{\mathbb{Z}}) := (\mathcal{O} \otimes_{\mathbb{Z}} \widehat{\mathbb{Z}})^\times \subset \mathrm{GL}_2(\widehat{\mathbb{Z}});
$$

2. (**Normalizer of Cartan over $K$**) When $F \not\subseteq K$ ($[L : K] = 2$), $\rho_{E, \infty}(G_K) \subseteq N_{\mathrm{GL}_2(\widehat{\mathbb{Z}})}(C_{\mathcal{O}}(\widehat{\mathbb{Z}}))$, and $\rho_{E, \infty}(G_K) \cap C_{\mathcal{O}}(\widehat{\mathbb{Z}}) = \rho_{E, \infty}(G_L)$ has index $2$ in $\rho_{E, \infty}(G_K)$ (equivalently, $\rho_{E, \infty}(G_K)$ is an open subgroup of $C_{\mathcal{O}}(\widehat{\mathbb{Z}}) \cup \gamma\,C_{\mathcal{O}}(\widehat{\mathbb{Z}})$ for the image $\gamma$ of any $\sigma \in G_K \setminus G_L$), of infinite index in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$;
3. (**Mod-$\ell$ behavior**) For every prime $\ell$ unramified in $F$ and not dividing the conductor of $\mathcal{O}$, $\bar{\rho}_{E,\ell}(G_K)$ is contained in the normalizer of a split Cartan subgroup of $\mathrm{GL}_2(\mathbb{F}_\ell)$ if $\ell$ splits in $F$, and in the normalizer of a non-split Cartan subgroup if $\ell$ is inert in $F$.

## Expansion

A formalizable expansion into elementary steps requires:

- main theorem of complex multiplication (Shimura–Taniyama) relating the Galois action on $E_{\mathrm{tors}}$ to the Artin reciprocity map on ideles $\mathbb{A}_L^\times$ and the Hecke Grössencharacter $\psi_{E/L}$;
- verification that $T(E)$ is locally free of rank $1$ over $\mathcal{O} \otimes \widehat{\mathbb{Z}}$;
- open-image proof for the Grössencharacter $\psi_{E/L}$ on $\mathbb{A}_L^\times \to (\mathcal{O} \otimes \widehat{\mathbb{Z}})^\times$ (Serre 1998, Chapter II, §2.8; Serre 1972, §4.5).

## Depends on

- [Adelic Galois representation of an elliptic curve](adelic-galois-representation-of-elliptic-curve.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)
- [Split Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-split-cartan-subgroup.md)
- [Nonsplit Cartan subgroup of $\mathrm{GL}_2(F)$](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/is-nonsplit-cartan-subgroup.md)
- [Main theorem of complex multiplication](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md)

## Proof depends on

- [Adelic Galois representation of an elliptic curve](adelic-galois-representation-of-elliptic-curve.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §4.5, <https://doi.org/10.1007/BF01405086>.
- Jean-Pierre Serre, *Abelian $\ell$-adic Representations and Elliptic Curves*, 2nd ed., A K Peters, 1998, Chapter II, §2.8, <https://doi.org/10.1201/9781439863862>.
- Joseph H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 151, Springer, 1994, Chapter II, §8, <https://doi.org/10.1007/978-1-4612-0851-8>.
