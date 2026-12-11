# Two scaling weights of the Coulomb Hamiltonian

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)$. Under normalized spatial dilation, $U(-s)H_0U(s)=e^{-2s}H_0$ on the unchanged free domain. In three dimensions let $V_\gamma$ be multiplication by $-\gamma/|x|$, $\gamma\in\mathbb R$. For the one-electron Hamiltonian $H^{(1)}=H_0+V_\gamma$ the chosen domain is $D(H_0)\cap D(V_\gamma)=D(H_0)=H^2(\mathbb R^3)$. For every real $s$,

$$U(-s)H^{(1)}U(s)=e^{-2s}H_0+e^{-s}V_\gamma,\qquad D\bigl(U(-s)H^{(1)}U(s)\bigr)=D(H^{(1)}).$$

## Depends on

- [Normalized spatial dilation](normalized-spatial-dilation.md)
- [Schrödinger sums with a degree-minus-one perturbation](schrodinger-sums-with-a-degree-minus-one-perturbation.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): on smooth functions each spatial derivative contributes a factor $e^{-s}$.
- [The unitary dilation group and its generator](the-unitary-dilation-group-and-its-generator.md)

## Expansion

Attach the passage from the scaling calculation on smooth test functions to the unchanged free and Coulomb operator domains in (10.5) and (10.10), pp. 258–259.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=271), AMS Graduate Studies in Mathematics 157, §10.2, p. 258, (10.5) and the following domain choice; p. 259, (10.8) and (10.10).
- Pinned Physlib gives the [Coulomb multiplier](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Basic.lean#L71 "QuantumMechanics.HydrogenAtom.potential_eq"); that formula alone is not the operator-domain identity.
