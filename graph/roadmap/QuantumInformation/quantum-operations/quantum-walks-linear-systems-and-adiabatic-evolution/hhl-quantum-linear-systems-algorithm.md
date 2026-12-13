# Harrow–Hassidim–Lloyd (HHL) quantum linear systems algorithm

Given an $s$-sparse $N \times N$ Hermitian matrix $A$ with eigenvalues in $[-1, -1/\kappa] \cup [1/\kappa, 1]$ ($\kappa \ge 1$) and $|b\rangle$, the HHL algorithm prepares $|\tilde{x}\rangle$ within $\varepsilon \in (0, 1)$ of $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$ in time $\tilde{O}(\log(N) s^2 \kappa^2 / \varepsilon)$.

Let $A \in M_N(\mathbb{C})$ ($N = 2^n \ge 2$) be an $s$-sparse Hermitian matrix rescaled so its eigenvalues $\lambda_j$ satisfy $1/\kappa \le |\lambda_j| \le 1$ for a known condition-number bound $\kappa \ge 1$ (non-Hermitian matrices reduce to the $2N \times 2N$ Hermitian dilation $\begin{pmatrix} 0 & A \\ A^\dagger & 0 \end{pmatrix}$), let $|b\rangle = \sum_j \beta_j |u_j\rangle$ be a unit vector preparable in $O(\mathrm{poly}(\log N))$ gates, and let $\varepsilon \in (0, 1)$.

(Harrow–Hassidim–Lloyd 2009, equations (1)–(5); arXiv:0811.3171v3, §2–§3) The HHL algorithm prepares a state $|\tilde{x}\rangle$ satisfying $\||\tilde{x}\rangle - |x\rangle\| \le \varepsilon$, where $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$, via three stages:

**(1) Phase estimation via sparse Hamiltonian simulation.** Simulate $e^{i A t_0}$ for $t_0 = O(\kappa / \varepsilon)$ using sparse Hamiltonian simulation and apply quantum phase estimation to map $|b\rangle|0^m\rangle \mapsto \sum_j \beta_j |u_j\rangle |\tilde{\lambda}_j\rangle$.

**(2) Controlled eigenvalue inversion.** Apply a controlled rotation on an ancilla qubit mapping $|\tilde{\lambda}_j\rangle |0\rangle \mapsto |\tilde{\lambda}_j\rangle \bigl(\sqrt{1 - C^2/\tilde{\lambda}_j^2}|0\rangle + \frac{C}{\tilde{\lambda}_j}|1\rangle\bigr)$ with normalization constant $C = \Theta(1/\kappa) \le \min_j |\tilde{\lambda}_j|$.

**(3) Uncomputation and amplitude amplification.** Uncompute the phase register via inverse phase estimation and apply $O(\kappa)$ rounds of amplitude amplification onto the $|1\rangle$ ancilla state (whose raw success probability is $\sum_j |\beta_j|^2 C^2/\lambda_j^2 = \Omega(1/\kappa^2)$), yielding total gate complexity $\tilde{O}\bigl(\log(N)\, s^2 \kappa^2 / \varepsilon\bigr)$.

## Proof sketch

Expanding $|b\rangle = \sum_j \beta_j |u_j\rangle$ in the eigenbasis of $A$, ideal phase estimation records $\tilde{\lambda}_j \approx \lambda_j$ to additive error $O(1/t_0) = O(\varepsilon/\kappa)$, which induces relative error $|\tilde{\lambda}_j^{-1} - \lambda_j^{-1}| / |\lambda_j^{-1}| = O(\varepsilon)$ uniformly because $|\lambda_j| \ge 1/\kappa$. Controlled rotation multiplies each amplitude $\beta_j$ by $C/\tilde{\lambda}_j \approx C/\lambda_j$, so conditioning on ancilla $|1\rangle$ prepares a state proportional to $\sum_j (\beta_j / \lambda_j)|u_j\rangle = A^{-1}|b\rangle$. Since $C = \Theta(1/\kappa)$ and $|\lambda_j| \le 1$, the success amplitude is $\ge C = \Omega(1/\kappa)$, requiring $O(\kappa)$ amplitude-amplification repetitions of a circuit whose sparse Hamiltonian simulation step runs for time $t_0 = O(\kappa/\varepsilon)$, giving $\tilde{O}(\log(N) s^2 \kappa^2 / \varepsilon)$ total gates.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)
- [Controlled powers of the simulated evolution](../../../ComputerScience/quantum-algorithms/quantum-phase-estimation/controlled-powers.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Proof depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [HHL postselection error for positive spectral support](hhl-postselected-state-error.md): Appendix A.2, Theorem 1(3), Eq. (A6) bounds the normalized output error when $\lambda_j\ge 1/\kappa$ throughout the input’s spectral support; the signed-spectrum statement above still requires an error bound for $|\lambda_j|\ge 1/\kappa$ that also covers negative eigenvalues.
- [Tail bound for sine-weighted phase estimation](sine-weighted-phase-estimation-tail.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Sources

- A. W. Harrow, A. Hassidim and S. Lloyd, *Quantum algorithm for linear systems of equations*, Phys. Rev. Lett. 103 (2009), 150502, equations (1)–(5) (full version arXiv:0811.3171v3, §2–§3). <https://doi.org/10.1103/PhysRevLett.103.150502>
