# Skein sequence of filtered Lee complexes at a positive crossing

Let $D$ be an oriented link diagram and $v$ a positive crossing of $D$. Let $D_0$ be the diagram with the $0$-smoothing at $v$, which inherits the orientation of $D$, and let $D_1$ be the diagram with the $1$-smoothing at $v$, with any orientation. Put $c'=n_-(D_1)-n_-(D)$. The filtered complexes $C_{\mathrm{Lee}}$ over $\mathbb Q$ and their descending quantum filtration are those of [Lee's filtered cochain complex](lee-filtered-chain-complex.md). There are cochain maps $\iota$ and $\pi$ that give, for all integers $i$ and $p$, a short exact sequence

$$
0\longrightarrow F^{p-3c'-2}C^{i-c'-1}_{\mathrm{Lee}}(D_1)\xrightarrow{\ \iota\ }F^pC^i_{\mathrm{Lee}}(D)\xrightarrow{\ \pi\ }F^{p-1}C^i_{\mathrm{Lee}}(D_0)\longrightarrow0 .
$$

They induce a long exact sequence

$$
\cdots\longrightarrow H^{i-c'-1}_{\mathrm{Lee}}(D_1)\xrightarrow{\iota_*}H^i_{\mathrm{Lee}}(D)\xrightarrow{\pi_*}H^i_{\mathrm{Lee}}(D_0)\xrightarrow{\ \partial\ }H^{i-c'}_{\mathrm{Lee}}(D_1)\longrightarrow\cdots
$$

in which, for every $p$, $\iota_*$ sends $F^p$ into $F^{p+3c'+2}$, $\pi_*$ sends $F^p$ into $F^{p-1}$, and $\partial$ sends $F^p$ into $F^{p-3c'-1}$.

## Depends on

- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)
- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md), for the two gradings
- [Face commutativity of the resolution cube and sign assignments](../khovanov-homology/cube-face-commutativity-and-sign-assignment.md), for the signs with $v$ as the last crossing
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Expansion

The proof has two steps: the states with the $1$-smoothing at $v$ span a subcomplex, with the stated shifts of both gradings, and the connecting map is computed with a lift in the right filtration step. The first step is the [skein sequence in Khovanov homology](../khovanov-homology/khovanov-skein-long-exact-sequence.md) with the edge maps of Lee's algebra.

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 3.1, Theorem 3.1, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015), for the sequence in Khovanov homology.

The filtered statement for Lee homology and its proof are derived here.
