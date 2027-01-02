# Localization of a finite spectrum at its chromatic type

Fix a prime $p$ and an integer $n\ge 0$. Write $K(i)$ for Morava
$K$-theory at height $i$. Let $F$ be a finite $p$-local spectrum of type
$n$, so $K(n)_*F\ne 0$ and $K(i)_*F=0$ for $0\le i<n$.
For $n>0$ choose a $v_n$-self-map $v\colon\Sigma^d F\to F$ with $d>0$;
for $n=0$ take $v=p\,\mathrm{id}_F$ in degree zero. Write $V=v^{-1}F$
for its telescope and $T(n)$ for any telescope representing the same
height-$n$ Bousfield class.

On $F$, the comparisons from localization through height $n$ to localization
at height $n$ alone are equivalences:

$$
L_n^f F \xrightarrow{\sim} L_{T(n)}F,\qquad
L_n F \xrightarrow{\sim} L_{K(n)}F.
$$

Here $L_n^f$ is finite chromatic localization and $L_n$ is localization at
Johnson–Wilson theory $E(n)$. The map from the first stage $F\to V$
exhibits $V$ as both localizations in the first comparison.

## Depends on

- [Chromatic type](../chromatic-type.md)
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic localization](../chromatic-localization.md)

## Proof depends on

- [Finite chromatic localization](finite-chromatic-localization.md), for the acyclic finite spectra, smashing and the description by a wedge of telescopes.
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md), for testing locality after smashing with a finite spectrum.
- [Triangulated structure on the stable homotopy category](../../stable-homotopy-theory/spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md), for the cofiber of $v$.
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md), for preservation of the telescope colimit.
- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md), for the lower-height acyclicity test.
- [Chromatic fracture square](../chromatic-fracture-square.md), for the comparison with $K(n)$-localization when $n>0$.

## Sources

- Jacob Lurie, [*Telescopic Localization*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture28.pdf), Harvard Math 252x, Lecture 28 (April 12, 2010), Proposition 1 and the discussion after Remark 2, for the finite localization map (denoted $L_n^t$ there) and the degree-zero convention.
- F. Luke Wolcott, [*Variations of the telescope conjecture and Bousfield lattices for localized categories of spectra*](https://arxiv.org/abs/1307.3351v2), *Pacific Journal of Mathematics* **276** (2015), 483–509, arXiv:1307.3351v2, §2.4, proof of Theorem 3.2 (pp. 9–10) and Lemma 3.10 with the preceding paragraph (p. 12), for the two comparisons.
