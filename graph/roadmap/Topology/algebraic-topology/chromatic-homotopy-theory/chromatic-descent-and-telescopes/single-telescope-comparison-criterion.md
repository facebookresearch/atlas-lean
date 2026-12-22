# Testing the height-$n$ comparison on one telescope

Fix a prime $p$ and an integer $n\ge 0$. Choose a finite $p$-local
spectrum $F$ of type $n$. Let $V=v^{-1}F$ be the telescope of a
positive-degree $v_n$-self-map if $n>0$, or of multiplication by $p$ if
$n=0$. Write $T(n)$ for a representative of the Bousfield class of $V$,
$K(n)$ for Morava $K$-theory and $L_n=L_{E(n)}$ for Johnson–Wilson
localization. A spectrum is $E$-local if every map to it from a spectrum
$A$ with $E\wedge A\simeq 0$ is null.

The following conditions are equivalent for this choice of $F$ and $v$:

1. $\langle T(n)\rangle=\langle K(n)\rangle$, meaning that the same spectra are acyclic for the two theories.
2. For every spectrum $X$, the canonical map $L_{T(n)}X\to L_{K(n)}X$ is an equivalence.
3. $V$ is $K(n)$-local.
4. $V$ is $E(n)$-local.
5. The canonical map $V\to L_n F$ extending the localization unit $F\to L_n F$ is an equivalence.

## Depends on

- [Chromatic type](../chromatic-type.md)
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md), for the class and the comparison in condition 2.
- [Chromatic localization](../chromatic-localization.md)

## Proof depends on

- [Localization of a finite spectrum at its chromatic type](localization-at-the-type-of-a-finite-spectrum.md), for the two single-height localizations of $F$.
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md), for the effect of $F\to V$ on Morava $K$-homology.
- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md)
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)
- [Morava K-theory](../morava-k-theory.md), for the Künneth isomorphism at height $n$.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, October 2026 online version, Definition 7.1.1 and Proposition 7.2.2 for locality and equality of localization functors; (7.5.4), Conjecture 7.5.5 and the discussion following it for the comparison map and the single-complex test.
- F. Luke Wolcott, [*Variations of the telescope conjecture and Bousfield lattices for localized categories of spectra*](https://arxiv.org/abs/1307.3351v2), *Pacific Journal of Mathematics* **276** (2015), 483–509, arXiv:1307.3351v2, §2.2, Definition 3.1 and Theorem 3.2 with its proof (pp. 9–10), for the equivalence of the class and telescope formulations and the identification of $L_n F$ with $L_{K(n)}F$.
