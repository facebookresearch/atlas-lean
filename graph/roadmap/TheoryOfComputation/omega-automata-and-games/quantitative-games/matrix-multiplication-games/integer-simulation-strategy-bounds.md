# Strategy bounds in the integer-matrix simulation

The proof task is to give effective move sets for the integer-matrix simulation of a two-counter program and verify the strategies for both possible outcomes of its run from two zero counters.

The authors' construction uses square matrices of dimension $|Q|+5$, where $Q$ is the finite set of instruction labels. A row vector has one coordinate for each label, two for the counters, and three auxiliary coordinates called $\mathrm{One}$, $E$ and $\mathrm{Neg}$. Eve chooses a matrix for an increment, a decrement, or the zero branch of a test. The zero branch negates the tested counter: it leaves zero unchanged but makes a positive counter negative. Adam's moves include the identity, initialization, and matrices that copy a coordinate into $\mathrm{Neg}$, adjust $\mathrm{Neg}$, or add it to $E$.

A complete expansion must specify a total translation on input programs and justify both pairs of strategy bounds. Write $P(\sigma,\tau)$ for the payoff when Adam plays strategy $\sigma$ and Eve plays strategy $\tau$.

- **Infinite run:** justify an Adam strategy with $P(\sigma,\tau)\le 1$ against every Eve strategy and an Eve strategy with $P(\sigma,\tau)\ge 1$ against every Adam strategy. The appendix considers Adam always choosing the identity, and Eve following the run from the beginning whenever Adam initializes.
- **Halting run:** justify an Adam strategy with $P(\sigma,\tau)\le 0$ against every Eve strategy and an Eve strategy with $P(\sigma,\tau)\ge 0$ against every Adam strategy. The appendix describes initializing, waiting for an invalid transition, copying its negative coordinate, adjusting the copy to $-1$, and then clearing $E$ and initializing again. The required conclusion concerns the **whole product matrix**, not just the vector encoding the simulated run. The lower bound uses nonnegativity of the norm payoff.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Matrix multiplication games](matrix-multiplication-games.md)
- [Payoff upper bounds guaranteed by Adam](../adam-ensures.md)
- [Payoff lower bounds guaranteed by Eve](../eve-ensures.md)

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, [“Entropy Games and Matrix Multiplication Games,” *STACS 2016*](https://doi.org/10.4230/LIPIcs.STACS.2016.11), §3.3, p. 11:6, Lemma 3 and the simulation outline; [full version, arXiv:1506.04885v3](https://arxiv.org/abs/1506.04885v3), appendix, “Proof of Lemmas 3 and 4,” pp. 16–18, the integer encoding and proof sketches of Lemmas A.1 and A.2.
