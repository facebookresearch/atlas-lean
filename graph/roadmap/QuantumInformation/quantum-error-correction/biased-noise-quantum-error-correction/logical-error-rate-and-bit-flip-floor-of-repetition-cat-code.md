# Logical error rate and bit-flip floor of the repetition-cat code

Under dominant phase-flip noise, a length-$n$ (phase-distance-$n$, odd $n$) repetition code of cat qubits with checks $X_j X_{j+1}$ corrects up to $(n - 1)/2$ phase flips while leaving physical bit flips undetected (quantum distance $1$), imposing a logical bit-flip floor $p_{X_L}$ that decays exponentially with cat amplitude.

**(Guillaud–Mirrahimi 2019, Section III.)** Consider an odd-length $n$-qubit phase-flip repetition code $\mathcal{R}_n^Z$ built from stabilized cat qubits, with stabilizer generators $X_j X_{j+1}$ ($1 \le j \le n - 1$). This code has phase-flip distance $d_Z = n$, correcting up to $(n - 1)/2$ phase flips, while its ordinary quantum distance is $d_X = 1$ because single-qubit physical bit flips commute with all checks and remain uncorrected. By selecting the code length $n$ so that the residual logical phase-flip probability $p_{Z_L}$ matches the unmitigated logical bit-flip probability $p_{X_L}$, Guillaud and Mirrahimi obtain an approximately unbiased effective logical error rate $\epsilon_L = p_{X_L} + p_{Z_L}$. The logical bit-flip rate $p_{X_L}$ sets a lower floor on achievable logical infidelity; because physical cat bit flips are exponentially suppressed in the mean photon number $|\alpha|^2$, this floor drops exponentially toward zero as $|\alpha|^2$ grows (reaching roughly $10^{-9}$ at $|\alpha|^2 = 10$ and $10^{-13}$ at $|\alpha|^2 = 15$ in their estimates).

## Depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section III. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
