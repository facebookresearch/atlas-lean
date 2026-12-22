# The shadow tomography problem

Given $N$ copies of an unknown $D$-dimensional state $\rho$, two-outcome observables $0 \preceq E_1, \dots, E_M \preceq I$, accuracy $\varepsilon > 0$ and confidence $\delta > 0$, output estimates $b_1, \dots, b_M$ with $|b_i - \mathrm{Tr}(E_i\rho)| \le \varepsilon$ for all $i$ simultaneously, with probability at least $1 - \delta$. The *sample complexity* is the least $N$ for which this is possible; collective (entangled) measurements on all copies are allowed unless stated otherwise.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- Scott Aaronson, "Shadow tomography of quantum states", STOC (2018), SIAM Journal on Computing 49(5) (2020); arXiv:1711.01053v2, Section 1.1, Problem 1, p. 2.
