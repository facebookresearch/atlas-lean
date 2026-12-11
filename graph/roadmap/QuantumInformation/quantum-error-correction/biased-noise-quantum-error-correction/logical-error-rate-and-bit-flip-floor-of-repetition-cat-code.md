# Logical error rate and bit-flip floor of the repetition-cat code

Under dominant phase-flip noise, the distance-$n$ repetition code of cat qubits ($n$ odd, stabilizers $X_j X_{j+1}$) corrects up to $(n - 1)/2$ phase flips while leaving physical bit flips undetected, imposing a logical bit-flip floor $p_{X_L}$ that decreases exponentially with cat size.

**(Guillaud–Mirrahimi 2019, Section III.)** Under dominant phase-flip noise, the distance-$n$ repetition code of cat qubits ($n$ odd, stabilizers $X_j X_{j+1}$) has a phase-flip error-correcting capacity of $(n - 1)/2$ and does not detect or correct physical bit-flip errors. Guillaud and Mirrahimi choose $n$ so that the probabilities $p_{Z_L}$ of a logical phase flip and $p_{X_L}$ of a logical bit flip are of comparable strength, giving an effective unbiased noise of strength $\epsilon_L := p_{X_L} + p_{Z_L}$; the achievable accuracy is bounded below by $p_{X_L}$, which decreases exponentially to zero as the cat size increases (about $10^{-9}$ at a mean photon number of $10$, and $10^{-13}$ at $15$).

## Depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
