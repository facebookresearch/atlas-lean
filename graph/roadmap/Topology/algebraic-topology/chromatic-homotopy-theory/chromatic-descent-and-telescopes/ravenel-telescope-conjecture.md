# Ravenel telescope conjecture

For a fixed prime $p$ and chromatic height $n \ge 0$, Ravenel's telescope conjecture asserts that the canonical map $L_{T(n)} X \to L_{K(n)} X$ is an equivalence for every spectrum $X$ (equivalently $\langle T(n) \rangle = \langle K(n) \rangle$; combined across heights $0 \le k \le n$, equivalently $L_n^f \simeq L_n$). It holds for $n = 0$ and $n = 1$.

Fix a prime $p$ and an integer $n \ge 0$. **Ravenel's telescope conjecture** at $(p, n)$ is the statement that any (and hence all) of the following equivalent conditions hold:

1. The Bousfield class of the height-$n$ mapping telescope coincides with the Bousfield class of Morava $K$-theory:

$$
\langle T(n) \rangle = \langle K(n) \rangle.
$$

2. For every spectrum $X$, the canonical localization comparison $L_{T(n)} X \to L_{K(n)} X$ is an equivalence (equivalently, the mapping telescope $v^{-1} F$ of a $v_n$-self-map on a finite $p$-local type-$n$ spectrum $F$ is $K(n)$-local, or equivalently $E(n)$-local).

When taken across all heights $0 \le k \le n$ simultaneously, conditions (1)–(2) are equivalent to the natural equivalence $L_n^f \xrightarrow{\sim} L_n$ of smashing localizations. At height $n = 0$, $T(0) = K(0) = H\mathbb{Q}$ so the statement holds tautologically; at height $n = 1$, it holds for every prime $p$ by the height-$1$ telescope theorem of Miller and Mahowald.

## Depends on

- [Mapping telescope of a periodic self-map](telescopic-spectrum.md)
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic localization](../chromatic-localization.md)

## Proof depends on

- [Localization of a finite spectrum at its chromatic type](localization-at-the-type-of-a-finite-spectrum.md), for the interpretation of $v^{-1}F$ as a localization of $F$.
- [Testing the height-$n$ comparison on one telescope](single-telescope-comparison-criterion.md), for the equivalences at a fixed height.
- [Sphere test for the finite chromatic localization comparison](finite-localization-sphere-test.md), for the simultaneous conditions through height $n$.
- [Mapping telescope of a periodic self-map](telescopic-spectrum.md), part 2, and [Morava K-theory](../morava-k-theory.md), for $T(0)$ and $K(0)$ respectively.
- [Height-one telescope theorem](height-one-telescope-theorem.md), for $n=1$ at every prime.

## Sources

- D. C. Ravenel, “Localization with respect to certain periodic homology theories”, *American Journal of Mathematics* **106** (1984), 351–414, Conjecture 10.5 (not read; unverified).
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies **128**, Princeton University Press, 1992, October 2026 online version, Proposition 1.5.2(i), (7.2.8), (7.5.4), Conjecture 7.5.5 and the discussion of heights zero and one on p. 83.
- F. Luke Wolcott, [*Variations of the telescope conjecture and Bousfield lattices for localized categories of spectra*](https://arxiv.org/abs/1307.3351v2), *Pacific Journal of Mathematics* **276** (2015), 483–509, arXiv:1307.3351v2, §1, Definition 3.1 and Theorem 3.2, for the formulations and their relationship.
