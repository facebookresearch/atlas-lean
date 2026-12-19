# The chromatic convergence theorem

For every finite $p$-local spectrum $X$, the localization maps induce
an equivalence

$$X\xrightarrow{\simeq}\operatorname{holim}_n L_nX.$$

For every integer $q$ the homotopy-group sequence of the tower is then

$$
0\longrightarrow\lim\nolimits^1_n\pi_{q+1}L_nX
\longrightarrow\pi_q X
\longrightarrow\lim\nolimits_n\pi_q L_nX
\longrightarrow0.
$$

For $X=\mathbb S_{(p)}$ this recovers the $p$-local sphere. The
equivalence is stated for finite spectra.

## Depends on

- [Chromatic localization](chromatic-localization.md)
- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-theory/stable-homotopy-groups.md)
- [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md)

## Proof depends on

- [The Adams–Novikov spectral sequence](adams-novikov-spectral-sequence.md), for the filtration on homotopy groups.
- [Johnson–Wilson localization is smashing](chromatic-smash-product-theorem.md), for the $BP$-convergence of the localization fibers in Ravenel's argument.
- [Milnor exact sequence for a tower of spectra](../stable-homotopy-theory/milnor-exact-sequence-of-a-tower.md), for both the tower of fibers and the displayed exact sequence.
- [Mittag–Leffler towers have vanishing first derived limit](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md), to conclude vanishing on the tower of fibers once its groups are pro-zero.
- [The Brown–Peterson localization theorem](brown-peterson-localization-theorem.md)

## Expansion

Write $C_nX=\operatorname{fib}(X\to L_nX)$. The [Brown–Peterson localization theorem](brown-peterson-localization-theorem.md) identifies $BP\wedge L_nX$ with $X\wedge L_nBP$, the comparison used to compute Brown–Peterson homology of the localization fibers. The remaining steps are to prove that $C_{n+1}X\to C_nX$ has positive $BP$-Adams filtration for all sufficiently large $n$ and, separately, that the $BP$-Adams spectral sequence for each fixed fiber converges with finite filtration in each stem. Long composites into a fixed stage then act trivially in each fixed stem, so the tower of fiber homotopy groups is pro-zero. Its limit and first derived limit vanish, which makes the fiber of the convergence map contractible. This does not require the tower $\{\pi_q L_nX\}_n$ itself to have zero first derived limit.

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Theorem 7.5.7 and §8.6, especially Lemmas 8.6.4–8.6.5.
- Jacob Lurie, [*The Chromatic Convergence Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture32.pdf), Lecture 32, Theorems 1 and 3, Proposition 4 and Proposition 7, for the corresponding $MU$-Adams approach.
- D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Proposition A.5.15, for the inverse-limit sequence of a tower of spectra.
