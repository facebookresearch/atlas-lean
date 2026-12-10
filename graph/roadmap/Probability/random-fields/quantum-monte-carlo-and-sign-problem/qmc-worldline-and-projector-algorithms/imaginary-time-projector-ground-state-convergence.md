# Imaginary-time ground-state projection and spectral-gap convergence

Applying the imaginary-time evolution operator $e^{-\tau(H - E_T)}$ to any trial state $|\psi_T\rangle$ with nonzero ground-state overlap filters out excited eigenstates at exponential rate $e^{-\tau \Delta}$ controlled by the spectral gap $\Delta = E_1 - E_0$.

Let $H = H^\dagger$ be a Hermitian operator on a finite-dimensional Hilbert space $\mathcal{H}$ with distinct eigenvalues $E_0 < E_1 < \dots < E_r$ ($r \ge 1$), spectral gap $\Delta := E_1 - E_0 > 0$, and orthogonal projector $\Pi_0$ onto the ground eigenspace $\ker(H - E_0 I)$. Let $|\psi_T\rangle \in \mathcal{H}$ be a normalized trial state satisfying $c_0 := \|\Pi_0 |\psi_T\rangle\|_2 > 0$, and for any real energy shift $E_T \in \mathbb{R}$ and imaginary time $\tau \ge 0$ define

$$
|\psi(\tau)\rangle := \frac{e^{-\tau (H - E_T)} |\psi_T\rangle}{\|e^{-\tau (H - E_T)} |\psi_T\rangle\|_2}.
$$

Then the normalized projected state $|\psi(\tau)\rangle$ is independent of $E_T$, converges to the normalized ground state $|\psi_0\rangle := \Pi_0 |\psi_T\rangle / c_0$ as $\tau \to \infty$, and satisfies the quantitative excited-state and energy bounds

$$
\|(I - \Pi_0)|\psi(\tau)\rangle\|_2 \le \frac{\sqrt{1 - c_0^2}}{c_0} \, e^{-\tau \Delta}, \qquad 0 \le \langle \psi(\tau) | H | \psi(\tau) \rangle - E_0 \le \frac{1 - c_0^2}{c_0^2} (\|H\| + |E_0|) \, e^{-2\tau \Delta}.
$$

## Proof sketch

Expand $|\psi_T\rangle = c_0 |\psi_0\rangle + \sum_{j \ge 1} c_j |\phi_j\rangle$ in an eigenbasis of $H$. Since $e^{-\tau(H - E_T)} |\psi_T\rangle = e^{-\tau(E_0 - E_T)} \bigl(c_0 |\psi_0\rangle + \sum_{j \ge 1} c_j e^{-\tau(E_j - E_0)} |\phi_j\rangle\bigr)$, the overall positive factor $e^{-\tau(E_0 - E_T)}$ cancels upon normalization. Using $E_j - E_0 \ge \Delta$ for every $j \ge 1$ and $\|e^{-\tau(H - E_0)} |\psi_T\rangle\|_2 \ge c_0 > 0$ yields both the amplitude and Rayleigh-quotient bounds immediately.

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Sources

- W. M. C. Foulkes, L. Mitas, R. J. Needs, and G. Rajagopal, *Quantum Monte Carlo simulations of solids*, Reviews of Modern Physics 73(1) (2001), 33–83, §III.A, [DOI:10.1103/RevModPhys.73.33](https://doi.org/10.1103/RevModPhys.73.33).
- M. P. Nightingale and C. J. Umrigar (eds.), *Quantum Monte Carlo Methods in Physics and Chemistry*, NATO ASI Series C 525, Springer (1999), Chapter 1, [DOI:10.1007/978-94-011-4455-1](https://doi.org/10.1007/978-94-011-4455-1).
