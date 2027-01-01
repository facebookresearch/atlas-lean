# Sphere test for the finite chromatic localization comparison

Fix a prime $p$ and an integer $n\ge 0$. Let $\mathbb S_{(p)}$ be the
$p$-local sphere, $L_n^f$ finite chromatic localization and $L_n$ localization
at Johnson–Wilson theory $E(n)$. For each $k\ge 0$ let $T(k)$ be a
height-$k$ telescope and $K(k)$ the Morava $K$-theory of that height.
At height zero take both to be the rational Eilenberg–Mac Lane spectrum
$H\mathbb Q$.

The following conditions are equivalent:

1. The comparison $L_n^f\mathbb S_{(p)}\to L_n\mathbb S_{(p)}$ is an equivalence.
2. The comparison $L_n^f X\to L_n X$ is an equivalence for every $p$-local spectrum $X$.
3. The Bousfield classes $\langle T(k)\rangle$ and $\langle K(k)\rangle$ agree for **every** $0\le k\le n$.

## Depends on

- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic localization](../chromatic-localization.md)
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)

## Proof depends on

- [Finite chromatic localization](finite-chromatic-localization.md), for smashing and the wedge description of the localizing theory.
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)
- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md)
- [Finite spectra of every chromatic type](../finite-spectrum-of-each-chromatic-type.md) and [the periodicity theorem](../periodicity-theorem.md), for the choice of a telescope at each height.
- [Localization of a finite spectrum at its chromatic type](localization-at-the-type-of-a-finite-spectrum.md), for finite localization at the type of each chosen complex.
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md), for vanishing of $K(j)_*T(k)$ when $j>k$.
- [Chromatic fracture square](../chromatic-fracture-square.md), for the steps from height $n$ down to $k$ on $T(k)$.
- [Testing the height-$n$ comparison on one telescope](single-telescope-comparison-criterion.md), for the locality criterion at height $k$.

## Sources

- F. Luke Wolcott, [*Variations of the telescope conjecture and Bousfield lattices for localized categories of spectra*](https://arxiv.org/abs/1307.3351v2), *Pacific Journal of Mathematics* **276** (2015), 483–509, arXiv:1307.3351v2, §2.4, Definition 3.1, Theorem 3.2 (second assertion) and Remark 3.4, for the bounded range of heights and the sphere test.
