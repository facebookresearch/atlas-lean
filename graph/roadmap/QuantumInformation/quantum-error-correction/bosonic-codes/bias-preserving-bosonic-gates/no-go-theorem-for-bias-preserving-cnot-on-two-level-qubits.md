# No-go theorem for continuous bias-preserving CNOT on two-level qubits

On two strictly two-level qubits, the unitaries $U \in U(4)$ with $[U Z_{1,2} U^\dagger, Z_{1,2}] = 0$ form a Lie group whose identity component does not contain $\mathrm{CNOT}$: $\mathrm{CNOT}$ cannot be obtained continuously from the identity in a bias-preserving process.

**(Guillaud–Mirrahimi 2019, Section III and Appendix, Definition 1, Lemma 1 and Theorem 1.)** Call $U \in U(4)$ *bias preserving* if $[U Z_{1,2} U^\dagger, Z_{1,2}] = 0$, that is, if $U Z_1 U^\dagger$ and $U Z_2 U^\dagger$ are linear combinations of $Z_1$, $Z_2$ and $Z_1 Z_2$.

**(1)** The set $B$ of bias-preserving unitaries is a Lie subgroup of $U(4)$, and the Lie algebra of its identity component $C$ is spanned by $I$, $Z_1$, $Z_2$ and $Z_1 Z_2$.

**(2)** $\mathrm{CNOT} \in B$ (since $\mathrm{CNOT}\, Z_1\, \mathrm{CNOT} = Z_1$ and $\mathrm{CNOT}\, Z_2\, \mathrm{CNOT} = Z_1 Z_2$) but $\mathrm{CNOT} \notin C$, so $\mathrm{CNOT}$ cannot be continuously obtained from the identity in a bias-preserving process. The source adds that a similar analysis can be performed for the Toffoli gate.

## Proof sketch

If $U(t) = e^{-i t H} \in B$ for small $t$, differentiating $[U(t) Z_{1,2} U(t)^\dagger, Z_{1,2}] = 0$ at $t = 0$ gives $[[H, Z_1], Z_{1,2}] = 0$ and $[[H, Z_2], Z_{1,2}] = 0$, forcing $H$ to lie in the span of $\{I, Z_1, Z_2, Z_1 Z_2\}$. Hence every unitary in the connected identity component $C$ is diagonal in the computational basis and commutes with $Z_1$ and $Z_2$, whereas $\mathrm{CNOT}$ maps $Z_2 \mapsto Z_1 Z_2 \neq Z_2$ and therefore lies outside $C$ (Guillaud–Mirrahimi 2019, Appendix, Lemma 1 and Theorem 1).

## Depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Proof depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III and Appendix, Definition 1, Lemma 1, Theorem 1. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Introduction. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
