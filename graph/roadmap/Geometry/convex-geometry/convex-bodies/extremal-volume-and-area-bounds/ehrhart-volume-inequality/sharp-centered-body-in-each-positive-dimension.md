# Centered bodies attaining the Ehrhart constant, as a statement

This is the statement that for every integer $n>0$ there exists a [lattice-centered body](is-lattice-centered-body.md) $K\subseteq\mathbb R^n$, that is, a convex compact set with nonempty interior, zero barycenter (the Lebesgue set average of the identity on $K$) and $\operatorname{int}(K)\cap\mathbb Z^n=\{0\}$, whose normalized volume $V(K)$, the real Lebesgue volume with the unit cube of volume one, is $(n+1)^n/n!$.

In Ehrhart's conjecture as Nill and Paffenholz state it (Adv. Geom. 14 (2014), Conjecture 1.1), equality holds exactly for the convex bodies unimodularly equivalent to $(n+1)\Delta_n$, where $\Delta_n=\operatorname{conv}\{0,e_1,\dots,e_n\}$.

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)
- [The centered dilation of the standard simplex](centered-simplex.md)

## Proof depends on

- [Barycenter of the centered simplex, as a statement](barycenter-of-the-centered-simplex.md)
- [Lattice-normalized volume of the centered simplex, as a statement](normalized-volume-of-the-centered-simplex.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8 (an unrefereed preprint).
- B. Nill and A. Paffenholz, [*On the equality case in Ehrhart's volume conjecture*](https://doi.org/10.1515/advgeom-2014-0001), *Adv. Geom.* 14 (2014), 579–586, §1: Conjecture 1.1 (read in the authors' copy, [arXiv:1205.1270v2](https://arxiv.org/abs/1205.1270v2)).
- [Claimed statement: `exists_centeredBody_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L56-L58)
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
