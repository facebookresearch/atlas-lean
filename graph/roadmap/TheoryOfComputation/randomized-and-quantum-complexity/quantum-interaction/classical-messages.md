# Classical communication on a message register

Let a message register have computational basis $\{|a\rangle:a\in\Sigma\}$ for a nonempty finite alphabet $\Sigma$. Classical transmission of this register is modeled by the completely dephasing channel $\Delta$ on its operators. Writing $E_a=|a\rangle\langle a|$, the channel is

$$
\Delta(X)=\sum_{a\in\Sigma} E_a X E_a.
$$

It preserves every diagonal entry and sets every off-diagonal entry to zero. Thus the transmitted message is a classical probability distribution, not necessarily a single basis state. A classical message can still be correlated with private memory: for a distribution $p$ and conditional memory states $\rho_a$, the joint state has the form $\sum_{a\in\Sigma}p(a)E_a\otimes\rho_a$. In a protocol with classical communication in both directions, this channel describes each transmission, whether the verifier is sending or receiving.

## Depends on

- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md)
- [Classical-quantum states](../../../QuantumInformation/quantum-shannon-theory/classical-quantum-information/classical-quantum-state.md)

## Proof depends on

None.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, [§2.2.3](https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf), pp. 94–96, equations (2.162), (2.167), and (2.170) (the ideal channel for classical communication, its Kraus operators, and correlations with other registers).
- J. Watrous, “Quantum computational complexity,” *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [arXiv:0804.3401v1](https://arxiv.org/abs/0804.3401v1), §II.2, p. 6 (the single-qubit channel), and §VI.2 (simulation of classical interactive proofs).
