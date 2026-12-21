# A robust proof of continuous symmetry breaking (Lieb's Problem C)

This page records an open problem: a research direction, not a theorem.

**Problem as posed (Lieb, 1999, Problem C).** "All the proofs mentioned above use infrared bounds, which so far require strict translation invariance. In contrast the Peierls argument is robust and requires only lower bounds on the exchange energies. Find a robust proof for the cases of continuous symmetry mentioned above, i.e, one that does not need perfect translation invariance."

The cases are those the same note lists before the problem: long-range order at low positive temperature for the classical Heisenberg model in dimension $D > 2$, proved by Fröhlich, Simon and Spencer ([their theorem](../continuous-spin-and-continuum-models/mermin-wagner-and-continuous-spins/frohlich-simon-spencer-infrared-bound.md)); at positive temperature for the quantum Heisenberg antiferromagnet with large enough spin, proved by Dyson, Lieb and Simon ([their theorem](../quantum-statistical-mechanics/kms-states-and-quantum-lattice-models/dyson-lieb-simon-quantum-infrared-bound.md)); and in the ground state of the antiferromagnet, in two dimensions for spin $1$ or greater and in dimensions $D > 2$ for every spin greater than $0$ (the note's references [3] and [4]).

For the classical spin $O(n)$ model with $n \ge 3$, long-range order with nearest-neighbour coupling constants that are not all equal but satisfy a lower bound $J_{i,j} \ge J > 0$ was not known in 2022 (Garban and Spencer; see the status below).

## Depends on

- [Fröhlich–Simon–Spencer infrared bound and long-range order in d >= 3](../continuous-spin-and-continuum-models/mermin-wagner-and-continuous-spins/frohlich-simon-spencer-infrared-bound.md)
- [Dyson–Lieb–Simon infrared bound and Néel order in the quantum Heisenberg antiferromagnet](../quantum-statistical-mechanics/kms-states-and-quantum-lattice-models/dyson-lieb-simon-quantum-infrared-bound.md)

## Proof depends on

The problem does not assume an answer.

## Status

The following was read on December 14, 2026; this page does not certify any later status.

- Garban and Spencer (2022), Remark 14(2), p. 19, on their disordered models: "The current setup also extends to subdomains $\Lambda \subset \mathbb Z^d$ whose edges are equipped with inhomogeneous coupling constants $(J_{i,j})_{i\sim j}$ as far as an elliptic condition $J_{i,j} \ge J > 0$ is satisfied. Note that for classical Spin O(n) model, such long-range orders with inhomogeneous elliptic coupling constants are not known due to the lack of Ginibre inequality as soon as n ≥ 3 ([Gin70])."
- Garban and Spencer (2022), §1.1, pp. 1–2: "For the O(2) symmetry class, the works [Gut80, FS82, KK86] apply to more general cases without reflection positivity. Moreover, Ginibre inequalities can be used to prove long range order for disordered ferromagnetic models by comparison to the translation invariant case analyzed in [FSS76]. In a series of papers, Balaban ([Bal95, Bal96, Bal98b, Bal98a]) developed robust techniques to prove O(n) symmetry breaking." Their own proof of continuous symmetry breaking for disordered models on the Nishimori line "does not use reflection positivity" (abstract), and they write that "in contrast to reflection positivity methods, it is mostly indifferent to the choice of domains in $\mathbb Z^d$ ($d \ge 3$) as well as coupling constants which may be spatially dependent" (§1.1, p. 2). Its XY case is [long-range order for the disordered XY model on the Nishimori line](xy-long-range-order-on-the-nishimori-line.md).
- Peled and Spinka (2019), §2.7, p. 26, on their Theorem 2.13 (long-range order for the spin $O(n)$ model on the $d$-dimensional discrete torus, $d \ge 3$, at large inverse temperature): the proof of Fröhlich, Simon and Spencer by reflection positivity "remains the main method to establish Theorem 2.13"; for $n \ge 3$, "the only alternative to reflection positivity is due to Balaban who has made rigorous elements of the renormalization group approach to the problem in a formidable series of papers".

## Expansion

A precise version of the problem fixes the model and its spin, the dimension, the class of couplings that replaces translation invariance (for example nearest-neighbour couplings bounded below, as in the Peierls argument the problem contrasts), the order parameter, the boundary conditions and the limit, separately for each case listed above. Keep the classical model with $n = 2$, where the sources above point to Ginibre inequalities and to proofs without reflection positivity, apart from $n \ge 3$, and the positive-temperature cases apart from the ground-state cases.

## Sources

- E. H. Lieb, "Long range order for the quantum Heisenberg model" (contributed January 27, 1999), in the collection of open problems in mathematical physics, Problem C and the abstract before it. <https://web.math.princeton.edu/~aizenman/OpenProblems_MathPhys/9901.HeisenbergFerr.html>
- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022), 093302, <https://doi.org/10.1063/5.0087024>, read in [arXiv:2109.01617v3](https://arxiv.org/abs/2109.01617v3) (March 27, 2023): abstract; §1.1, pp. 1–2; Remark 14(2), p. 19.
- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.), *Sojourns in Probability Theory and Statistical Physics – I*, Springer Proceedings in Mathematics & Statistics, Springer, Singapore (2019), 246–320, <https://doi.org/10.1007/978-981-15-0294-1_10>, read in [arXiv:1708.00058v3](https://arxiv.org/abs/1708.00058v3): §2.7, p. 26.
