# Nonhalting on empty input reduces to stability

From a Turing machine $M$ one can compute the finite pattern tables $P_1(M)$ of a nonempty two-dimensional subshift such that

$$
P_1(M)\in P_{\rm stab}\quad\Longleftrightarrow\quad M\text{ does not halt on the empty input}.
$$

Here $P_{\rm stab}$ tests Besicovitch stability under Bernoulli noise. Thus it is $\Pi^0_1$-hard under computable many-one reductions, and in particular undecidable.

## Proof idea

If the computation runs forever, no blue–green phase can start. The reconstruction grids then have densities tending to zero. If it halts, the color discrepancies have a positive lower bound independent of the noise. These are the two implications of Theorem 5.1.

## Depends on

- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)
- [Besicovitch stability under Bernoulli noise](bernoulli-noise-model/stability-under-bernoulli-noise.md)
- [The halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [The arithmetical class Πₙ](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by Turing machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reconstruction of the nonhalting blank-input simulation](blank-input-simulation-grid.md)
- [Density of sites outside the simulation squares](density-outside-red-squares.md)
- [Stability from reconstruction on successively sparser grids](multiscale-reconstruction-stability.md)
- [Halting creates a persistent color discrepancy](halting-creates-a-color-obstruction.md)
- [Recognizability and reduction to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/re-pred-iff-many-one-reducible-halting-s.md)
- [Recognizable predicates are precisely Σ₁](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Undecidability of halting on a fixed input](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, §2.2 and Theorem 5.1, with Propositions 5.5–5.6.
- Gayral and Sablik, §2.2, cite R. I. Soare, *Recursively Enumerable Sets and Degrees*, Part A, Chapter IV, Theorem 3.2, for the completeness of the halting and totality problems.
