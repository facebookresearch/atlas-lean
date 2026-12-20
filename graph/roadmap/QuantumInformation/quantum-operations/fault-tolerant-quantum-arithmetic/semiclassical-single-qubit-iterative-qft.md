# Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform

When an $m$-qubit inverse quantum Fourier transform is immediately followed by computational-basis measurement in phase estimation or Shor order finding, the $m$-qubit control register can be replaced by a single sequentially recycled qubit with classically controlled $Z$-phase feedback, reproducing the exact output distribution.

Consider an $m$-qubit phase-estimation or Shor order-finding circuit ($m \ge 1$) that prepares $|+\rangle^{\otimes m} \otimes |\psi\rangle$, applies controlled powers $U^{2^k}$ controlled on qubit $k \in \{0, \dots, m - 1\}$, applies $\mathrm{QFT}_{2^m}^\dagger$ (mapping $2^{-m/2}\sum_{y=0}^{2^m-1} e^{2\pi i \varphi y}|y\rangle \mapsto |x\rangle$ for $\varphi = x / 2^m$ with $x = \sum_{k=0}^{m-1} x_k 2^k$), and measures all $m$ control qubits in the computational basis to obtain $(x_{m-1}, \dots, x_0) \in \{0, 1\}^m$.

**(Theorem, Griffiths–Niu 1996; Beauregard 2003, Section 3).** Because each controlled-phase gate in $\mathrm{QFT}_{2^m}^\dagger$ is diagonal in the computational basis and (before bit-reversal swaps) the highest-exponent control wire $k = m - 1$ undergoes $H$ first and produces the *least-significant* output bit $x_0$, acting thereafter only as a control for phase gates on wires $m - 2, \dots, 0$, the exact joint outcome distribution $\Pr(x_{m-1}, \dots, x_0)$ is preserved by replacing the $m$-qubit control register with a *single* control qubit iterated over $m$ stages $r = 1, \dots, m$:

1. Initialize the control qubit in $|+\rangle = H|0\rangle$;
2. Apply controlled-$U^{2^{m - r}}$ on the target register;
3. Apply the single-qubit $Z$-rotation $R_Z(-\theta_r)$ determined purely by the classical bits $(x_0, \dots, x_{r-2})$ measured in earlier stages,

$$
\theta_r = \pi \sum_{j = 1}^{r - 1} \frac{x_{j - 1}}{2^{r - j}};
$$

4. Apply $H$, measure in the computational basis to record bit $x_{r - 1} \in \{0, 1\}$, and reset the control qubit to $|0\rangle$.

Consequently, the $2n$-qubit control register of Shor's algorithm collapses to $1$ logical qubit without altering the exact sampling probability of any outcome $x = \sum_{k=0}^{m-1} x_k 2^k \in \{0, \dots, 2^m - 1\}$.

## Depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)
- [Shor's state after the Fourier transform](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/transformed-state.md)

## Proof depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)
- [Shor's state after the Fourier transform](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/transformed-state.md)

## Sources

- R. B. Griffiths and C.-S. Niu, *Semiclassical Fourier Transform for Quantum Computation*, Phys. Rev. Lett. 76 (1996), 3228–3231. [https://doi.org/10.1103/PhysRevLett.76.3228](https://doi.org/10.1103/PhysRevLett.76.3228)
- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Section 3. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
