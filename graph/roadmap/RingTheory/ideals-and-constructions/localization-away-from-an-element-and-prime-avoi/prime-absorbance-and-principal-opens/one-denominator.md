# One denominator for each prime localization

Let $R$ be a commutative ring with $1\ne0$. It has prime absorbance exactly when every prime $\mathfrak p$ admits an element $f\notin\mathfrak p$ for which the canonical $R$-algebra map

$$R[1/f]\longrightarrow R_{\mathfrak p}$$

is an isomorphism. The target inverts all elements outside $\mathfrak p$; the map is from the localization at the powers of the single element $f$. An abstract isomorphism of rings is not the map in this criterion.

## Depends on

- [Prime absorbance for arbitrary families](absorbing-prime-intersections.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md), for the prime ideals of a localization.

## Proof depends on

- [When the primes below each prime form a principal open](principal-open-generizations.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Undergraduate ring theory: a reading guide](../../../commutative-rings/undergraduate-ring-theory-reading-guide.md), §3, for the fact that every proper ideal lies in a maximal ideal and every maximal ideal is prime.
- [Avoiding a prime and its contraction](../prime-spectrum-not-mem-comap-as-ideal-if.md)

## Expansion

The forward direction needs the unit criterion in $R[1/f]$ and the universal property of localization at $R\setminus\mathfrak p$: once the images of all those denominators are units, obtain a map $R_{\mathfrak p}\to R[1/f]$ and use uniqueness to identify it as the inverse of the canonical map. For the converse, identify the two images on prime spectra by contraction.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §4, Theorem 4.2(ii)–(iv), pp. 6–7, and the proof of (ii) ⇒ (iii). Published in *Journal of Algebra* 582 (2021), 88–99.
