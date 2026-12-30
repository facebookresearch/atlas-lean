# Strict two-block verification of Steane stabilizer ancillas

For Steane's seven-qubit code, choose a Pauli basis $B\in\{Z,X\}$ and a no-input preparation circuit $E$ with seven ordered output qubits. With no faults, $E$ prepares the encoded $+1$ eigenstate of the corresponding logical Pauli $\bar B$. Run two disjoint copies of $E$, one for the candidate and one for the verifier. Apply a CNOT between each pair of corresponding qubits, with the candidate as control for $B=Z$ and the verifier as control for $B=X$. Measure every verifier qubit in the $B$ eigenbasis and record its sign. For a signed operator $\epsilon\prod_{j\in J}B_j$, with $\epsilon\in\{+1,-1\}$, $J\subseteq\{1,\ldots,7\}$, and $B_j$ acting as $B$ on qubit $j$ and as the identity elsewhere, define its parity sign as $\epsilon$ times the product of the recorded signs indexed by $J$. The $B$-type stabilizer subgroup consists of the stabilizers whose tensor factors are identities or copies of $B$, up to an overall sign. Reject if any of its three independent generators has parity sign $-1$. Otherwise the measured syndrome is trivial, and the logical parity can be read without a classical correction: accept exactly when a signed $B$-type representative of $\bar B$ has parity sign $+1$. This rule is independent of the chosen generators and representative, since parity signs multiply and any two such representatives differ by a member of the subgroup. One attempt returns an accept or reject flag and retains the unmeasured candidate only on acceptance. The verifier is always discarded. The quantum operations specify the intended actions at physical locations that can fail; the classical rule is applied without error to the recorded signs.

## Depends on

- [Steane's seven-qubit code](../small-stabilizer-codes/steane-seven-qubit-code.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)
- [Transversal gate](transversal-gate.md)

## Proof depends on

None.

## Sources

- P. Aliferis, D. Gottesman and J. Preskill, Quantum accuracy threshold for concatenated distance-3 codes, Quantum Information and Computation 6 (2006), 97–165, arXiv:quant-ph/0504218v3, Section 7.2.2, ancilla-verification paragraphs leading into Figure 7; Section 8.1, rejection rule on arXiv p. 31 and Figure 11 on arXiv p. 32.
