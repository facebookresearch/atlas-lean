# No-go theorem for continuous bias-preserving CNOT on two-level qubits

On two strictly two-level qubits, the unitaries $U \in U(4)$ satisfying $[U Z_j U^\dagger, Z_k] = 0$ for all $j, k \in \{1, 2\}$ form a Lie subgroup whose identity component consists solely of diagonal unitaries and excludes $\mathrm{CNOT}$, preventing any continuous two-level bias-preserving path from $I$ to $\mathrm{CNOT}$.

**(Guillaud–Mirrahimi 2019, Section III and Appendix, Definition 1, Lemma 1 and Theorem 1.)** Call $U \in U(4)$ *bias preserving* if $[U Z_j U^\dagger, Z_k] = 0$ for every pair of indices $j, k \in \{1, 2\}$ (equivalently, $U Z_1 U^\dagger$ and $U Z_2 U^\dagger$ lie in the diagonal span $\operatorname{span}_{\mathbb{C}}\{I, Z_1, Z_2, Z_1 Z_2\}$; being traceless, each is a linear combination of $Z_1, Z_2, Z_1 Z_2$).

**(1)** The set $B \subset U(4)$ of bias-preserving unitaries is a closed Lie subgroup of $U(4)$. The Hermitian Hamiltonian generators of its identity component $C$ are the real linear combinations of $\{I, Z_1, Z_2, Z_1 Z_2\}$ (so the real tangent Lie algebra $\mathfrak{c} \subset \mathfrak{u}(4)$ of $C$ is spanned over $\mathbb{R}$ by $\{-i I, -i Z_1, -i Z_2, -i Z_1 Z_2\}$).

**(2)** $\mathrm{CNOT} \in B$ (since $\mathrm{CNOT}\, Z_1\, \mathrm{CNOT} = Z_1$ and $\mathrm{CNOT}\, Z_2\, \mathrm{CNOT} = Z_1 Z_2$) whereas $\mathrm{CNOT} \notin C$, so no continuous path in $B$ connects $I$ to $\mathrm{CNOT}$. Guillaud and Mirrahimi note that the same Lie-group obstruction carries over to the three-qubit Toffoli gate.

## Proof sketch

If $U(t) = e^{-i t H} \in B$ for small $t$ with Hermitian $H$, differentiating $[U(t) Z_j U(t)^\dagger, Z_k] = 0$ at $t = 0$ gives $[[H, Z_j], Z_k] = 0$ for all $j, k \in \{1, 2\}$. Expanding $H$ in the two-qubit Pauli basis forces every component carrying $X$ or $Y$ on either qubit to vanish, so $H \in \operatorname{span}_{\mathbb{R}}\{I, Z_1, Z_2, Z_1 Z_2\}$ (and $-i H \in \mathfrak{c}$). Every unitary in the connected identity component $C$ is therefore diagonal in the computational basis and fixes $Z_1$ and $Z_2$ under conjugation, whereas $\mathrm{CNOT}$ conjugates $Z_2$ to $Z_1 Z_2 \neq Z_2$ and hence cannot lie in $C$ (Guillaud–Mirrahimi 2019, Appendix, Lemma 1 and Theorem 1).

## Depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Proof depends on

- [Bias-preserving quantum gate and continuous evolution](bias-preserving-quantum-gate-and-channel.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III and Appendix, Definition 1, Lemma 1, Theorem 1. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- S. Puri et al., *Bias-preserving gates with stabilized cat qubits*, Sci. Adv. 6 (2020), eaay5901, Introduction. [https://doi.org/10.1126/sciadv.aay5901](https://doi.org/10.1126/sciadv.aay5901)
