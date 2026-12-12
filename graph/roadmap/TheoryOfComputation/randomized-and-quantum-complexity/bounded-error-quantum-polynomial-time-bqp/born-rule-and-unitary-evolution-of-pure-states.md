# Born rule and unitary evolution for pure states

Let $\mathcal{X}$ be a finite-dimensional complex Euclidean space and $u \in \mathcal{X}$ a unit vector.

1. **Measurement.** Let $\mu$ be a measurement on $\mathcal{X}$, a family $(\mu(a))_{a \in \Sigma}$ of positive semidefinite operators indexed by a finite set $\Sigma$ with $\sum_a \mu(a) = 1$. The probability $\langle \mu(a), uu^* \rangle = \operatorname{Tr}(\mu(a)^* uu^*)$ of outcome $a$ on the state $uu^*$ equals $u^* \mu(a) u$. If $\mu(a)$ is a projection, it equals $\lVert \mu(a) u \rVert^2$.
2. **Unitary evolution.** For a unitary operator $U$ on $\mathcal{X}$, $(Uu)(Uu)^* = U (uu^*) U^*$. So the unitary channel $X \mapsto U X U^*$ sends the pure state of $u$ to the pure state of $Uu$.

## Depends on

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Proof sketch

Since $\mu(a)$ is Hermitian, the cyclic property of the trace gives $\operatorname{Tr}(\mu(a) u u^*) = u^* \mu(a) u$. A projection $\Pi$ satisfies $\Pi = \Pi^* \Pi$, so $u^* \Pi u = (\Pi u)^* (\Pi u) = \lVert \Pi u \rVert^2$. Finally, $(Uu)^* = u^* U^*$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>: Section 1.1, equation (1.81) (the inner product $\langle A, B \rangle = \operatorname{Tr}(A^* B)$); Section 2.1.2, equation (2.12) (pure states $uu^*$); Section 2.2, Example 2.14, equation (2.50) (unitary channels $\Phi(X) = U X U^*$); Section 2.3.1, Definition 2.34 and equation (2.201) (a measurement $\mu : \Sigma \to \mathrm{Pos}(\mathcal{X})$ with $\sum_a \mu(a) = 1_{\mathcal{X}}$ gives outcome $a$ on $\rho$ with probability $p(a) = \langle \mu(a), \rho \rangle$).
