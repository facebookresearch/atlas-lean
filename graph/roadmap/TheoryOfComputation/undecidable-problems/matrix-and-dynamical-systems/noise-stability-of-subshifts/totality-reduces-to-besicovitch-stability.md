# Totality reduces to Besicovitch stability in the plane

There is a computable map taking a Turing machine $M$ with finite input alphabet $\Sigma$ to the finite forbidden patterns $P_2(M)$ of a two-dimensional subshift such that

$$
P_2(M)\in P_{\rm stab}\quad\Longleftrightarrow\quad M\text{ halts on every }u\in\Sigma^*.
$$

Thus testing whether a finite presentation defines a nonempty subshift stable under Bernoulli noise in Besicovitch distance is $\Pi^0_2$-hard under computable many-one reductions, already on $\mathbb Z^2$.

## Proof idea

Lemma 5.9 uses a single nonhalting input to produce a positive discrepancy at arbitrarily small noise. For a total machine, Proposition 5.10 gives reconstruction for the grid at every scale; the grid densities tend to zero, so Corollary 4.2 gives stability. The reduction is from the many-one complete totality problem, not from blank-input halting.

## Depends on

- [The Toeplitz input channel in the totality construction](robinson-input-channel.md)
- [Besicovitch stability under Bernoulli noise](bernoulli-noise-model/stability-under-bernoulli-noise.md)
- [Total codes](../../../computability/totality-problem-for-programs/total-code.md)
- [The arithmetical class Πₙ](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [A single nonhalting input obstructs stability](nonhalting-input-noise-obstruction.md)
- [A total machine gives reconstruction at every input scale](total-machines-reconstruct.md)
- [Density of sites outside the simulation squares](density-outside-red-squares.md)
- [Stability from reconstruction on successively sparser grids](multiscale-reconstruction-stability.md)
- [Many-one completeness of totality](../../../degrees-and-hierarchies/arithmetical-hierarchy/totality-and-finiteness-index-sets-are-complete.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §2.2 and Theorem 5.11, with Lemma 5.9, Proposition 5.10 and Corollary 4.2.
- Gayral and Sablik, §2.2, cite R. I. Soare, *Recursively Enumerable Sets and Degrees*, Part A, Chapter IV, Theorem 3.2, for the completeness of the halting and totality problems.
