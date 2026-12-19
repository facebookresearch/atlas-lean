# Four qubits are needed to correct one erasure

The least $n$ for which some two-dimensional subspace of $n$ qubits has
[distance at least $2$](../distance-of-a-quantum-code/has-distance-at-least.md), equivalently
[corrects one erasure](../distance-of-a-quantum-code/distance-d-code-corrects-d-minus-1-erasures.md) (any error on one
known qubit), is $n = 4$. For $n = 4$ the span of

$$|\bar 0\rangle = \tfrac{1}{\sqrt 2}(|0000\rangle + |1111\rangle), \qquad |\bar 1\rangle = \tfrac{1}{\sqrt 2}(|1001\rangle + |0110\rangle)$$

works; no two-dimensional subspace of two or three qubits does. The [quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md)
$k + 2(d - 1) \le n$ would allow $n = 3$, so it is not attained here.

Proof (Grassl, Beth and Pellizzari): both codewords and their Hadamard transforms have only even-weight components, so a
single bit flip is detected in both bases. Conversely, a code correcting one erasure that has a one-qubit factor in one
code state has it in all (their Theorem 1); every two-dimensional subspace of two qubits contains a product state
(Lemma 1), which excludes $n = 2$ (Theorem 2), and $n = 3$ reduces to $n = 2$ (Theorem 3); numbers as in the journal article.

## Expansion

- Prove that if every unit vector of a code $C$ of $n$ qubits that corrects one erasure has the form $|\theta_0\rangle\otimes|\psi\rangle$ at a fixed position, then the vectors $|\psi\rangle$ span a code of $n-1$ qubits of the same dimension that corrects one erasure (stated without proof in Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, Corollary 2).
- Prove that for $n\in\{0,1\}$ no two-dimensional subspace of the $n$-qubit space corrects one erasure (used without proof in Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C).
- Prove that if a two-dimensional subspace of three qubits corrects one erasure and $|\bar 0\rangle=|0\rangle|\Phi_0\rangle+|1\rangle|\Phi_1\rangle$, $|\bar 1\rangle=|0\rangle|\Theta_0\rangle+|1\rangle|\Theta_1\rangle$ is an orthonormal basis of it, written along the first qubit, then $\langle\Theta_i|\Phi_j\rangle=0$ for all $i,j\in\{0,1\}$ (Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, proof of Theorem 5).
- Prove that if, in addition, no vector of that subspace has a one-qubit factor, then $|\Phi_0\rangle,|\Phi_1\rangle$ are linearly independent, as are $|\Theta_0\rangle,|\Theta_1\rangle$, so that their spans are orthogonal two-dimensional subspaces whose direct sum is the space of the second and third qubits (Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, proof of Theorem 5).
- Prove that, in that case, after a local unitary transformation and, if needed, an exchange of the second and third qubits, $|\bar 0\rangle=|\alpha\rangle|b_1\rangle+|\beta\rangle|b_2\rangle$ and $|\bar 1\rangle=|\gamma\rangle|b_3\rangle+|\delta\rangle|b_4\rangle$ with first-qubit vectors $|\alpha\rangle,|\beta\rangle,|\gamma\rangle,|\delta\rangle$ and the orthonormal basis $|b_1\rangle=|00\rangle$, $|b_2\rangle=k_1|01\rangle-k_2\bar b_{31}|10\rangle+k_2\bar b_{30}|11\rangle$, $|b_3\rangle=b_{30}|10\rangle+b_{31}|11\rangle$, $|b_4\rangle=-\bar k_2|01\rangle-\bar k_1\bar b_{31}|10\rangle+\bar k_1\bar b_{30}|11\rangle$ of the second and third qubits, where $|k_1|^2+|k_2|^2=1$, $|b_{30}|^2+|b_{31}|^2=1$ and $k_2\neq0$ (Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, proof of Theorem 5, equation (7)).
- Prove that the conditions for correcting one erasure at the second or third position then give $\langle\delta|\beta\rangle=\langle\gamma|\beta\rangle=0$ when $k_1\neq0$ or $b_{30}\neq0$, and that when $k_1=b_{30}=0$ the vector $|\bar 1\rangle$ has the factor $|1\rangle$ at the third position (Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, proof of Theorem 5, equations (8)–(12) and its four cases).
- Prove that $\langle\delta|\beta\rangle=\langle\gamma|\beta\rangle=0$ implies $|\beta\rangle=0$ or that $|\gamma\rangle,|\delta\rangle$ are linearly dependent, and that in either case a vector of the subspace has a one-qubit factor (stated without proof in Grassl, Beth and Pellizzari, 1997, arXiv:quant-ph/9610042v2, Section III.C, proof of Theorem 5).

## Depends on

- [Distance of a quantum code (lower bound)](../distance-of-a-quantum-code/has-distance-at-least.md)
- [A code of distance $d$ corrects $d - 1$ erasures](../distance-of-a-quantum-code/distance-d-code-corrects-d-minus-1-erasures.md)
- [Correctable errors on a quantum code](../knill-laflamme-conditions/is-correctable.md)
- [The quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md)

## Proof depends on

- [Necessity of the Knill–Laflamme conditions](../knill-laflamme-conditions/knill-laflamme-of-is-correctable.md)
- [A code of distance $d$ corrects $d - 1$ erasures](../distance-of-a-quantum-code/distance-d-code-corrects-d-minus-1-erasures.md)
- [A one-qubit factor is common to all code states](one-qubit-factor-is-common-to-all-code-states.md)
- [A two-qubit subspace has a product state in a basis](two-qubit-subspace-has-a-product-state-in-a-basis.md)
- [No two-qubit code corrects one erasure](no-two-qubit-code-corrects-one-erasure.md)

## Background

- [The quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md)

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, arXiv:quant-ph/9610042; in the journal article Section III.A (conditions), Section III.B (the four-qubit code) and Section III.C (minimality: Theorem 1, Lemma 1, Theorems 2 and 3); the arXiv version numbers these Lemma 3 and Theorems 4 and 5.
- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, arXiv:quant-ph/9610042v2 (1997), read; published as Phys. Rev. A 56 (1997), 33–38.
