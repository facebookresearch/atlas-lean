# Conditioning the decimated plus-phase Ising measure on the alternating configuration decouples into a decorated-lattice zero-field Ising model

Let $\mu_\beta^+$ be the plus-phase infinite-volume Gibbs measure of the zero-field nearest-neighbor Ising model on $\mathbb{Z}^2$ at inverse temperature $\beta > 0$, let $T_{\mathrm{dec}}$ be the $b = 2$ decimation map restricting configurations to the even sublattice $(2\mathbb{Z})^2 \cong \mathbb{Z}^2$, and let $\mu'_\beta = \mu_\beta^+ \circ T_{\mathrm{dec}}^{-1}$ be the renormalized (decimated) image measure. Let $\eta^{\mathrm{alt}} \in \{-1, +1\}^{(2\mathbb{Z})^2}$ be the alternating ("checkerboard") configuration on the decimated sublattice.

**Claim.** Conditioning $\mu_\beta^+$ on the renormalized spins $\sigma'$ equal to $\eta^{\mathrm{alt}}$ on $(2\mathbb{Z})^2$ decouples the interaction field seen by the remaining (undecimated) sites $\mathbb{Z}^2 \setminus (2\mathbb{Z})^2$ from the fixed decimated spins: because $\eta^{\mathrm{alt}}$ alternates sign, every nearest-neighbor coupling between an undecimated site and its decimated neighbors sums, when it is not itself cancelled, in a pattern that makes the conditional law of the undecimated spins given $\sigma' = \eta^{\mathrm{alt}}$ exactly the *zero-field* nearest-neighbor Ising Gibbs measure, at the same inverse temperature $\beta$, on the graph whose vertex set is $\mathbb{Z}^2 \setminus (2\mathbb{Z})^2$ with the edges it inherits from $\mathbb{Z}^2$: this is the *decorated square lattice*, made of two undecimated-site types (sites with two decimated and two undecimated neighbors, and sites with four undecimated neighbors), not itself isomorphic to the plain nearest-neighbor $\mathbb{Z}^2$ lattice.

This page states only the decoupling and the zero-field form of the conditional law; the exact coordination structure of the decorated lattice and the verification that the induced zero-field Ising model on it has an unbounded-cluster (long-range-order) regime at large $\beta$ are left to a separate page.

## Depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): the decimation map as an instance of block-spin RG
- [DLR states of the Ising model](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/README.md): the plus-phase Gibbs measure $\mu_\beta^+$

## Proof depends on

- [DLR states of the Ising model](../../gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/README.md): the DLR conditional specification of $\mu_\beta^+$, applied to the conditioning event $\sigma' = \eta^{\mathrm{alt}}$ on the decimated sublattice

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Section 4.1.2 (Israel's example, the alternating configuration (4.2) and Steps 0–3, pp. 977–987), [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183).
- R. B. Israel, "Banach algebras and Kadanoff transformations", in J. Fritz, J. L. Lebowitz, and D. Szász (eds.), *Random Fields: Rigorous Results in Statistical Mechanics and Quantum Field Theory*, Colloquia Mathematica Societatis János Bolyai 27, North-Holland, 1981, 593–608 (the original example of this conditioning argument, cited by van Enter–Fernández–Sokal, Section 4.1.2).
