# Landweber filtration theorem

Fix a prime $p$. Let $A=BP_*=\mathbb Z_{(p)}[v_1,v_2,\ldots]$ be the
[Brown–Peterson coefficient ring](../../brown-peterson-spectrum.md) and let
$\Gamma=BP_*BP$ be its [ring of cooperations](../../bp-cooperations.md).
Put $v_0=p$, $I_0=(0)$ and
$I_n=(v_0,\ldots,v_{n-1})$ for positive integers $n$. Give $A/I_n$ the
quotient coaction from the [invariance of $I_n$](invariant-prime-ideals.md).

Let $N$ be a graded left $\Gamma$-comodule whose underlying $A$-module is
[finitely presented](../../../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md).
There is a finite filtration by graded subcomodules

$$
0=N_0\subseteq N_1\subseteq\cdots\subseteq N_r=N
$$

such that for each $1\leq j\leq r$ there are $d_j\in\mathbb Z$ and $n_j\in\mathbb Z_{\geq 0}$
with an isomorphism of graded $\Gamma$-comodules

$$
N_j/N_{j-1}\cong \Sigma^{d_j}(A/I_{n_j}).
$$

Here $(\Sigma^d M)_k=M_{k-d}$. The index $n_j$ is finite and may vary with
$j$; $n_j=0$ gives a shift of $A$. The zero comodule admits the filtration
of length zero.

## Depends on

- [The Brown–Peterson spectrum](../../brown-peterson-spectrum.md)
- [Brown–Peterson cooperations](../../bp-cooperations.md)
- [Invariant prime ideals and their quotient comodules](invariant-prime-ideals.md)
- [Finite presentation of a module](../../../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Integer shifts of graded modules](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/shift.md), with $\Sigma^d M=M(-d)$.

## Proof depends on

- [Testing finite presentation on a finite free cover](../../../../../RingTheory/modules/nakayama-and-finite-modules/kernel-of-free-cover.md), for a cover by homogeneous generators.
- [Morava–Landweber invariant prime ideal theorem](invariant-prime-ideals.md), for the primitives in each quotient.
- [Localization preserves Noetherianity](../../../../../RingTheory/noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/localizations.md), for $\mathbb Z_{(p)}$.
- [Hilbert basis theorem](../../../../../RingTheory/noetherian-and-artinian-rings/hilbert-basis-theorem.md), for polynomial rings in finitely many generators.
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../../../RingTheory/noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Ascending chain condition for Noetherian modules](../../../../../RingTheory/noetherian-and-artinian-rings/noetherian-acc.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., online revision of April 29, 2026, §4.2, last paragraph of p. 115, for the filtration theorem, and Theorem 4.3.2 for the invariant ideals.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies **128**, Princeton University Press, 1992, October 2026 online version, §B.5, (B.5.19), p. 180, for the graded statement with a suspension of $BP_*/I_n$ at each step.
- Supplementary reading: M. Hovey and N. Strickland, [*Comodules and Landweber exact homology theories*](https://arxiv.org/abs/math/0301232v1), preprint arXiv:math/0301232v1 (2003), proof of Corollary 4.3, p. 12, and Theorem 5.7, pp. 16–17.
- P. S. Landweber, *Homological properties of comodules over $MU_*(MU)$ and $BP_*(BP)$*, Amer. J. Math. **98** (1976), 591–610, Theorem 2.3 (not read; unverified).
