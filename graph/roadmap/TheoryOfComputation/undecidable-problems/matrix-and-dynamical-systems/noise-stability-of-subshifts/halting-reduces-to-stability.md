# Halting on empty input reduces to stability

For a Turing machine $M$, the two-channel planar construction $S_1(M)$ effectively gives a finite family of forbidden patterns satisfying

$$
S_1(M)\in P_{\rm stab}\quad\Longleftrightarrow\quad M\text{ halts on the empty input}.
$$

Here membership means that the subshift is nonempty and Besicovitch-stable under Bernoulli noise. Hence the stability problem is $\Sigma^0_1$-hard under computable many-one reductions.

## Proof idea

With no halt, the blue–green channel remains free, and the color flips from the bumpy corners give the same $1/8$ obstruction as for the red–black example. A halt freezes that channel back through the smaller scales. Above the first halting scale the reconstruction argument applies with the same grids outside red squares.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)
- [Besicovitch stability under Bernoulli noise](bernoulli-noise-model/stability-under-bernoulli-noise.md)
- [The halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [The arithmetical class Σₙ](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Color flips at obscured Robinson crosses](color-flips-on-obscured-macrotiles.md)
- [Alignment inside a clear enhanced Robinson patch](alignment-of-enhanced-robinson-macrotiles.md)
- [Density of sites outside the simulation squares](density-outside-red-squares.md)
- [Stability from reconstruction on successively sparser grids](multiscale-reconstruction-stability.md)
- [Recognizability and reduction to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md)
- [Recognizable predicates are precisely Σ₁](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §2.2 and Proposition 5.7 with its proof.
- Gayral and Sablik, §2.2, cite R. I. Soare, *Recursively Enumerable Sets and Degrees*, Part A, Chapter IV, Theorem 3.2, for the completeness of the halting and totality problems.
