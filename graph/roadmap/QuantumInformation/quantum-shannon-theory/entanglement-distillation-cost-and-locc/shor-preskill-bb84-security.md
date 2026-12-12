# Shor–Preskill theorem: unconditional information-theoretic security of BB84 quantum key distribution

The Bennett–Brassard 1984 (BB84) prepare-and-measure quantum key distribution protocol is unconditionally secure against arbitrary coherent quantum eavesdropping attacks whenever the observed quantum bit error rate lies below the Shor–Preskill threshold $11\%$.

**Theorem (Shor and Preskill, 2000; Mayers, 2001).** Consider the BB84 quantum key distribution protocol over a noisy, adversarially controlled quantum channel, with error reconciliation and privacy amplification based on a family of CSS quantum error-correcting codes. Whenever the asymptotic bit-flip and phase-flip error rate $Q$ estimated on a random sample of test qubits satisfies

$$
1 - 2 h_2(Q) > 0 \qquad (\text{equivalently, } Q < Q_0 \approx 0.110028),
$$

where $h_2(Q) = -Q \log_2 Q - (1 - Q) \log_2(1 - Q)$ is the binary entropy function, for every rate $R < 1 - 2 h_2(Q)$ the protocol either aborts or extracts an $R n$-bit shared secret key $K$ between Alice and Bob that agrees with probability $1 - 2^{-\Omega(n)}$ and whose mutual information (and Holevo information) with any measurement on Eve's arbitrary coherent quantum ancilla is exponentially small ($\le 2^{-\Omega(n)}$).

## Depends on

- [Hashing inequality for distillation and bound entanglement of PPT states](hashing-bound-and-bound-entanglement-of-ppt-states.md)
- [Distance of a CSS code](../../quantum-error-correction/css-codes/distance-of-a-css-code.md)

## Proof depends on

- [Hashing inequality for distillation and bound entanglement of PPT states](hashing-bound-and-bound-entanglement-of-ppt-states.md)
- [Distance of a CSS code](../../quantum-error-correction/css-codes/distance-of-a-css-code.md)

## Expansion

Formalize the Shor–Preskill reduction chain from entanglement distillation to prepare-and-measure BB84: (1) begin with the Lo–Chau entanglement-purification QKD protocol where Alice and Bob share noisy EPR pairs and distill nearly perfect Bell pairs using a CSS code $C_1 / C_2$ correcting both bit-flip and phase-flip errors up to rate $Q$ (achievable whenever $1 - 2 h_2(Q) > 0$ by the Gilbert–Varshamov existence of CSS codes); (2) prove that fidelity $\ge 1 - 2^{-\Omega(n)}$ to $|\Phi^+\rangle^{\otimes m}$ bounds Eve's Holevo and accessible mutual information by $2^{-\Omega(n)}$; and (3) commute Alice's and Bob's $Z$-basis key measurements past the CSS phase-error correction (which depends only on coset privacy amplification via $C_2$, never needing quantum memory) to prove that prepare-and-measure BB84 produces the exact same classical–quantum joint state with Eve as the CSS entanglement-distillation protocol.

## Sources

- P. W. Shor and J. Preskill, "Simple proof of security of the BB84 quantum key distribution protocol", *Physical Review Letters* 85(2) (2000), 441–444.
- D. Mayers, "Unconditional security in quantum cryptography", *Journal of the ACM* 48(3) (2001), 351–406.
