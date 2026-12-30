# Finite chromatic localization

For a prime $p$ and integer $n \ge 0$, the finite chromatic localization $L_n^f$ is the Bousfield localization away from the thick subcategory $\mathcal{C}_{n+1}$ of finite $p$-local spectra of type at least $n + 1$. Equivalently $L_n^f = L_{T(0) \vee \cdots \vee T(n)}$; it is smashing and admits a canonical localization map $L_n^f X \to L_n X$.

Fix a prime $p$ and an integer $n \ge 0$. A spectrum $Y$ is **$L_n^f$-local** if $[F, Y]_* = 0$ for every finite $p$-local spectrum $F \in \mathcal{C}_{n+1}$ (equivalently for a single finite type-$(n+1)$ spectrum $F(n+1)$, by the thick subcategory theorem). The **finite chromatic localization** functor $L_n^f \colon \mathrm{Sp}_{(p)} \to \mathrm{Sp}_{(p)}$ is the Bousfield localization onto the $L_n^f$-local spectra.

By Miller's theorem on finite localizations:

1. $L_n^f$ is a **smashing localization**: for every $p$-local spectrum $X$, the canonical map $X \simeq \mathbb{S}_{(p)} \wedge X \to L_n^f \mathbb{S}_{(p)} \wedge X$ induces an equivalence

$$
L_n^f X \xrightarrow{\;\sim\;} L_n^f \mathbb{S}_{(p)} \wedge X.
$$

2. The Bousfield class of $L_n^f \mathbb{S}_{(p)}$ coincides with the wedge of telescopes through height $n$:

$$
\langle L_n^f \mathbb{S}_{(p)} \rangle = \langle T(0) \vee T(1) \vee \cdots \vee T(n) \rangle.
$$

3. Because every $E(n)$-local spectrum is $L_n^f$-local (every $F \in \mathcal{C}_{n+1}$ has $K(i)_* F = 0$ for $0 \le i \le n$, hence $E(n)_* F = 0$), there is a canonical natural transformation $L_n^f \to L_n$ of localization functors on $\mathrm{Sp}_{(p)}$, which is a natural equivalence ($L_n^f X \xrightarrow{\sim} L_n X$ for every spectrum $X$) if and only if $L_{T(k)} \to L_{K(k)}$ is a natural equivalence for every $0 \le k \le n$.

## Expansion

- Existence and smashingness of finite chromatic localization.
- The Bousfield class of the finite localization of the sphere.
- The inclusion of the two classes of local spectra.
- The heightwise criterion for the comparison to be an equivalence.

## Depends on

- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Chromatic localization](../chromatic-localization.md)
- [The thick subcategory theorem](../thick-subcategory-theorem.md)
- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md)
- [The category of spectra](../../stable-homotopy-theory/spectra.md)
- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [Sphere Spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Chromatic type](../chromatic-type.md)
- [Johnson–Wilson theory](../johnson-wilson-theory.md)
- [Morava K-theory](../morava-k-theory.md)
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [The thick subcategory theorem](../thick-subcategory-theorem.md)
- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md)
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)
- [Comparison of localizations with nested local objects](../../../../CategoryTheory/localization-of-categories/arrows-tested-by-local-objects/comparison-of-localizations-with-nested-local-objects.md)

## Sources

- H. R. Miller, “Finite localizations”, *Boletín de la Sociedad Matemática Mexicana* (2) **37** (1992), 383–389 (not read; unverified).
- M. Hovey and N. P. Strickland, *Morava $K$-theories and Localisation*, Memoirs of the American Mathematical Society **139** (1999), no. 666, Section 6 (not read; unverified).
