# Universal torsors and the algebraic Brauer–Manin set

For a smooth proper geometrically integral variety $X$ over a number field $K$ with finitely generated torsion-free geometric Picard group, the algebraic Brauer–Manin set $X(\mathbb{A}_K)^{\operatorname{Br}_1}$ equals the union of the adelic images of all universal torsors of $X$.

**Theorem (Colliot-Thélène–Sansuc main theorem of descent, 1987).** Let $K$ be a number field and let $X$ be a smooth proper geometrically integral $K$-variety such that $\operatorname{Pic}(\overline{X})$ is a finitely generated torsion-free abelian group (and $H^0(\overline{X}, \mathbb{G}_m) = \overline{K}^\times$). Let $T$ be the Néron–Severi $K$-torus whose character group is $\widehat{T} = \operatorname{Pic}(\overline{X})$. A $T$-torsor $f \colon \mathcal{T} \to X$ is a **universal torsor** if its type $\lambda(f) \in \operatorname{Hom}_{G_K}(\widehat{T}, \operatorname{Pic}(\overline{X}))$ is the identity map. Then:

1. if $X(\mathbb{A}_K)^{\operatorname{Br}_1} \ne \emptyset$, a universal torsor exists over $X$ (the elementary obstruction vanishes);
2. the algebraic Brauer–Manin set equals the union of the adelic images of all universal torsors over $X$:

$$
X(\mathbb{A}_K)^{\operatorname{Br}_1} = \bigcup_{f_{\mathcal{T}} \colon \mathcal{T} \to X \text{ universal}} f_{\mathcal{T}}\bigl(\mathcal{T}(\mathbb{A}_K)\bigr),
$$

which equals $X(\mathbb{A}_K)^f$ for any fixed universal torsor $f$ when one exists (and $\emptyset$ when no universal torsor exists).

More generally (Harari–Skorobogatov 2002), for any smooth projective geometrically integral $X/K$, the algebraic Brauer–Manin set equals the descent locus attached to all torsors under groups of multiplicative type.

## Expansion

This is an umbrella theorem of Colliot-Thélène–Sansuc descent theory. A formalizable expansion needs:

- the fundamental exact sequence of Colliot-Thélène–Sansuc $0 \to H^1(K, T) \to H^1(X, T) \xrightarrow{\text{type}} \operatorname{Hom}_{G_K}(\widehat{T}, \operatorname{Pic}(\overline{X})) \to H^2(K, T)$;
- compatibility of cup products in $H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m)$ with the Poitou–Tate duality pairing for $K$-tori $T$;
- exactness of Poitou–Tate global duality for tori (identifying local solvability of a twist $f^\sigma$ with orthogonality to $\operatorname{Br}_1(X)$).

## Depends on

- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [Global reciprocity and the Brauer–Manin inclusion](../brauer-manin-obstruction/manin-reciprocity-inclusion.md)

## Proof depends on

- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)

## Sources

- Jean-Louis Colliot-Thélène and Jean-Jacques Sansuc, *La descente sur les variétés rationnelles, II*, Duke Mathematical Journal 54 (1987), no. 2, 375–492, §3, <https://doi.org/10.1215/S0012-7094-87-05420-2>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §6.1, <https://doi.org/10.1017/CBO9780511549588>.
- David Harari and Alexei N. Skorobogatov, *Non-abelian cohomology and rational points*, Compositio Mathematica 130 (2002), no. 3, 241–273, <https://doi.org/10.1023/A:1014326906247>.
