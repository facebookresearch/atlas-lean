# Fault-tolerant preparation of encoded ancilla states for the seven-qubit code

For Steane's $[[7, 1, 3]]$ code there are [fault-tolerant preparation gadgets](../fault-tolerance-and-threshold/fault-tolerant-preparation-gadget.md)
for the encoded states $|\bar 0\rangle$ and $|\bar +\rangle$ and for the encoded magic state
$|\bar 0\rangle + e^{i\pi/4} |\bar 1\rangle$. The encoded $|\bar 0\rangle$ comes from a non-fault-tolerant
encoding circuit followed by verification against an independently prepared ancilla, which the candidate controls by a transversal CNOT and which is then measured in the $Z$ basis; the state is rejected when
the measured $Z$-type syndrome is nontrivial or when the decoded logical $\bar Z$ is $-1$ (a logical $X$ takes $|\bar 0\rangle$
to $|\bar 1\rangle$ without changing the syndrome). This test does not see the $X$-type checks. For $|\bar +\rangle$ the roles
of $X$ and $Z$ are exchanged (Aliferis, Gottesman and Preskill, Section 7.2.2, Fig. 7). Alternatively,
Shor-style measurement of the generators of the augmented stabilizer $\langle S, \bar Z \rangle$ (respectively
$\langle S, \bar X \rangle$), starting from any input, repeated and followed by the correction to the $+1$ eigenspace,
prepares the same states. The magic state is the
unique codeword in the $+1$ eigenspace of the Clifford operator $e^{i\pi/4} \bar X \bar S^{*}$, which can be measured
fault-tolerantly with verified cat states and repetition.

## Expansion

For the encoded zero and plus states, the strict two-block screen specifies what is measured and when the candidate is kept. The remaining steps are to specify the physical encoders and give the full Prep A and Prep B proofs for $t=1$: account for faults in both encoders, the verification gates, the measurements, and any waits, and show that an accepted output with at most one fault has no more erroneous qubits than faults and decodes to the intended state. The alternative Shor-style preparations require circuits for measuring and correcting the augmented stabilizers, together with their repetition rules and the same two preparation checks. For the magic state, the ideal cat-state readout and the fault-free two-round preparation establish the zero-fault case on a code-space input. The noisy construction requires the verified cat-state encoder and verifier, the syndrome extraction circuits, and a location-by-location Prep A and Prep B proof for $t=1$ covering initial encoding, both measurement rounds, and the final correction or its classical record. These checks must account for the Shor-style measurement construction cited as [44] in Gottesman's survey. The alternative construction cited there as [10] likewise requires its own circuit and fault analysis.

## Depends on

- [Fault-tolerant preparation gadget](../fault-tolerance-and-threshold/fault-tolerant-preparation-gadget.md)
- [Steane's seven-qubit code](../small-stabilizer-codes/steane-seven-qubit-code.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)
- [Magic states](magic-state.md)

## Proof depends on


- [Transversal CNOT and CSS codes](transversal-cnot-and-css-codes.md): bitwise CNOT acts as the logical CNOT on two Steane blocks
- [Strict two-block verification of Steane stabilizer ancillas](steane-two-block-ancilla-screen.md)
- [Ideal cat-state readout of the Steane magic-state observable](steane-cat-clifford-readout.md)
- [Fault-free two-round Steane magic-state preparation](ideal-steane-magic-state-preparation.md)

## Sources

- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 4.6.
- P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*, Quantum Inf. Comput. 6 (2006), 97–165, arXiv:quant-ph/0504218.
