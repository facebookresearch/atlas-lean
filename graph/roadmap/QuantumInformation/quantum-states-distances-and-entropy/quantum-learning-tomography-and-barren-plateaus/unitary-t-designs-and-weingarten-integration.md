# Unitary t-designs

A distribution $\nu$ on $U(d)$ is a unitary $t$-design if its $t$-fold twirl equals the Haar twirl on $(\mathbb{C}^d)^{\otimes t}$.

Let $d \ge 2$ and $t \ge 1$ be integers, and let $\mu_H$ be the normalized Haar probability measure on $U(d)$. A probability measure (or finite weighted ensemble) $\nu$ on $U(d)$ is an *(exact) unitary $t$-design* if for every operator $X \in \mathcal{L}((\mathbb{C}^d)^{\otimes t})$,

$$
\mathbb{E}_{U \sim \nu}\bigl[U^{\otimes t} X (U^\dagger)^{\otimes t}\bigr] = \int_{U(d)} U^{\otimes t} X (U^\dagger)^{\otimes t}\, d\mu_H(U).
$$

## Depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/computational-complexity/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Sources

- C. Dankert, R. Cleve, J. Emerson and E. Livine, *Exact and approximate unitary 2-designs and their application to fidelity estimation*, Phys. Rev. A 80 (2009), 012304, Section II. <https://doi.org/10.1103/PhysRevA.80.012304>
