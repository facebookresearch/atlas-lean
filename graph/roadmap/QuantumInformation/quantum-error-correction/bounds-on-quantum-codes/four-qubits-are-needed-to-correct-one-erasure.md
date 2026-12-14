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

Proof steps:

- the verification that the displayed four-qubit code corrects one erasure (Grassl, Beth and Pellizzari, Section III.B);
- the three-qubit impossibility result (Section III.C, journal Theorem 3, arXiv Theorem 5);
- the step that shortening a common one-qubit factor preserves erasure correction;
- the cases of length zero and one in the lower bound.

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
- Grassl, Beth and Pellizzari, Section III.B: the four-qubit code and detection of a bit flip in both bases.
- Grassl, Beth and Pellizzari, Section III.C, journal Theorem 3 (arXiv Theorem 5): the three-qubit impossibility result and reduction to two qubits.

## Background

- [The quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md)

## Sources

- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, arXiv:quant-ph/9610042; in the journal article Section III.A (conditions), Section III.B (the four-qubit code) and Section III.C (minimality: Theorem 1, Lemma 1, Theorems 2 and 3); the arXiv version numbers these Lemma 3 and Theorems 4 and 5.
