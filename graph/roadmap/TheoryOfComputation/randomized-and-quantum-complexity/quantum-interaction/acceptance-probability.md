# Acceptance probability for a fixed prover

Let $V$ and $P$ be a compatible quantum verifier and prover on input $x$. Compose their operations in message order, acting as the identity on the other party's private memory at each turn. Let $\rho$ be the resulting reduced density matrix on the register measured by the verifier. If the verifier's binary measurement has accepting effect $0\leq E\leq I$ and rejecting effect $I-E$, with $I$ the identity on that register, the acceptance probability of this particular interaction is

$$
p_{\mathrm{acc}}(V,P;x)=\operatorname{Tr}(E\rho).
$$

For Watrous's output-qubit convention, the verifier measures the designated qubit in the computational basis, accepting on $1$ and rejecting on $0$. Here $\rho$ is its two-by-two density matrix, $E=|1\rangle\langle 1|$, and the acceptance probability is the diagonal entry $\langle 1|\rho|1\rangle$. If there are no messages, the measured state is the output of the verifier's circuit on $x$ alone.

## Depends on

- [Turns in a quantum interaction](turns.md)
- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- J. Watrous, “Quantum computational complexity,” *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [arXiv:0804.3401v1](https://arxiv.org/abs/0804.3401v1), §VI.1, Figure 11 and the paragraph on p. 26 following the description of the prover (compose the circuits, then measure the output); §VI.2 (zero messages).
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, [Chapter 2](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf), Definition 2.34 and equation (2.201) (probability of a measurement outcome), and Example 2.41 (standard-basis readout).
- S. Beigi, P. W. Shor and J. Watrous, “Quantum interactive proofs with short messages,” *Theory of Computing* 7 (2011), [arXiv:1004.0411v2](https://arxiv.org/abs/1004.0411v2), §2.4, pp. 7–8 (acceptance qubit and outcome $1$).
