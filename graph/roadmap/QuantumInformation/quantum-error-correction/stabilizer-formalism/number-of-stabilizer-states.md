# The number of stabilizer states

The number of $n$-qubit [stabilizer states](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/stabilizer-groups-and-stabilizer-states.md),
counted as states up to global phase, is

$$N_n = 2^n \prod_{k=0}^{n-1} \big( 2^{n-k} + 1 \big) = 2^{(1/2 + o(1)) n^2} .$$

## Sources

- S. Aaronson and D. Gottesman, *Improved simulation of stabilizer circuits*, Phys. Rev. A 70 (2004), 052328, arXiv:quant-ph/0406196, Section II, Proposition 2 and its proof.
