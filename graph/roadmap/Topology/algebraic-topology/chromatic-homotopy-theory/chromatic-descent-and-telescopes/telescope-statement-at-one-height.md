# Equivalent forms of the telescope statement at one height

Fix a prime $p$ and a height $n\ge1$. Let $F$ be a finite $p$-local spectrum of type $n$ with a $v_n$-self-map $v\colon\Sigma^dF\to F$, and let $T=v^{-1}F$ be its [mapping telescope](telescopic-spectrum.md). The following are equivalent:

1. $T$ is $E(n)$-local;
2. $T$ is $K(n)$-local;
3. the map $T\to L_{K(n)}T\simeq L_{K(n)}F$ is an equivalence;
4. $\langle T(n)\rangle=\langle K(n)\rangle$, that is, $T$ and $K(n)$ have the same acyclic spectra;
5. $L_{T(n)}X\to L_{K(n)}X$ is an equivalence for every spectrum $X$.

So if one of these statements holds for one spectrum $F$ of type $n$ and one $v_n$-self-map of $F$, then it holds for all. For $n=1$ they are also equivalent to

6. $L_1^fX\to L_1X$ is an equivalence for every $p$-local spectrum $X$.

## Depends on

- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md), for $\langle T(n)\rangle$ and the map in 5
- [Finite chromatic localization](finite-chromatic-localization.md), for $L_1^f$
- [Chromatic localization](../chromatic-localization.md)
- [Chromatic type](../chromatic-type.md)
- [Periodic self-map at a chromatic height](../vn-self-map.md)

## Proof depends on

- [Bousfield class of Johnson–Wilson theory](../johnson-wilson-bousfield-class.md)
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)
- [Finite chromatic localization](finite-chromatic-localization.md), for the localization of a finite spectrum of type $n$ and the case $n=1$
- [The nilpotence theorem](../nilpotence-theorem.md)
- [The Morava K-theory cellular spectral sequence for a short cell range](../morava-k-short-cell-spectral-sequence.md), for $K(m)$ of large height
- [Spanier–Whitehead duality for finite spectra](../../stable-homotopy-theory/spectra-and-framed-bordism/spanier-whitehead-duality.md)

## Expansion

First compare the list with the cited section. A good expansion gives a page to the equivalences $L_nF\simeq L_{K(n)}F$ and $L_n^fF\simeq T$ for a finite spectrum $F$ of type $n$.

## Related topics

- [Ravenel telescope conjecture](ravenel-telescope-conjecture.md): it states 1, 2, 4 and 5 as forms of the conjecture; their equivalence is proved here

## Sources

- D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics Studies **128**, Princeton University Press, 1992, Chapter 7, Section 7.5 (not read; unverified), for the comparison of the two localizations.
- The form given here and its proof are derived here.
