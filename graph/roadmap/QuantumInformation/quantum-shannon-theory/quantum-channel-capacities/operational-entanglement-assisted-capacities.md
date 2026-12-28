# Operational entanglement-assisted classical and quantum capacities

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a memoryless quantum channel. All registers are nonzero finite-dimensional complex Hilbert spaces, and $\mathcal L(A)$ denotes the linear operators on $A$. Fix a block length $n\ge 1$ and a message length $m\ge 0$, both integers. Write $M_m=(\mathbb C^2)^{\otimes m}$, with $M_0=\mathbb C$.

An assisted code uses a pure state shared in advance on registers $T_A\otimes T_B$, independent of the message. There is no bound on their finite dimensions. The sender applies an encoding channel from $M_m\otimes T_A$ to $A^{\otimes n}$. The only communication is through $\Phi^{\otimes n}$. The receiver applies a decoding channel from $B^{\otimes n}\otimes T_B$ to $M_m$. Denote the decoded state for a unit input vector $\psi$ by $\sigma_\psi$.

Choose one of the two families $\Gamma=(\Gamma_m)_{m\ge 0}$ of allowed inputs below. For $0<\varepsilon<1$, let $r_n(\Gamma,\varepsilon)$ be the supremum of $m/n$ over message lengths for which there is a single code satisfying

$$
\langle\psi|\sigma_\psi|\psi\rangle>1-\varepsilon
\qquad\text{for every }\psi\in\Gamma_m.
$$

The test probability here is the square of the root fidelity with the pure input. Set

$$
K_\Gamma(\Phi)=\lim_{\varepsilon\downarrow 0}\limsup_{n\to\infty}r_n(\Gamma,\varepsilon).
$$

The classical capacity $C_E(\Phi)$ in bits per use takes $\Gamma_m$ to be the computational basis indexed by $m$-bit strings. The quantum capacity $Q_E(\Phi)$ in qubits per use takes $\Gamma_m$ to be the entire unit sphere of $M_m$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

This is a definition.

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §I, pp. 4–6 (noiseless channels as targets and (1), (4)), Theorem 1 and footnote 1 on p. 8, §II.A, p. 13 (pure entanglement resource), and §II.C, p. 21 (block protocol).
