# Yang–Yang pressure of the repulsive Bose gas

Let $c,T>0$ and $\mu\in\mathbb R$. For the one-dimensional Lieb–Liniger Bose gas with contact coefficient $2c$ in units $\hbar=2m=k_{\mathrm B}=1$, let $\varepsilon$ be the real Yang–Yang solution with $\varepsilon(k)-k^2$ bounded. For a ring of length $L>0$ let $H_{N,L}$ be the repulsive periodic Hamiltonian on the symmetric $N$-particle space for $N\ge2$, and take the free periodic Laplacian $-\partial_x^2$ for $N=1$. With the vacuum term written separately, set

$$
Z_L=1+\sum_{N=1}^{\infty} e^{\mu N/T}\operatorname{Tr}\big(e^{-H_{N,L}/T}\big).
$$

The thermodynamic pressure exists and equals the negative minimum of the continuum grand potential per length:

$$
P(T,\mu)=\lim_{L\to\infty}\frac{T}{L}\log Z_L=-\min_{\rho,\rho_h}\mathcal G(\rho,\rho_h)=\frac{T}{2\pi}\int_{\mathbb R}\log\!\left(1+e^{-\varepsilon(k)/T}\right)\,dk.
$$

## Depends on

- [Self-adjoint Hamiltonian of the periodic contact form](lieb-liniger-waves/self-adjoint-ring-hamiltonian.md)
- [Real dressed energy of the repulsive gas](yang-yang-iteration/real-dressed-energy.md)
- [Grand potential functional of the Bethe densities](yang-yang-free-energy/free-energy-functional.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Minimum grand potential per length](yang-yang-free-energy/equilibrium-grand-potential.md)
- [Periodicity and spectrum of a coordinate Bethe wave](lieb-liniger-waves/periodic-coordinate-ansatz.md)
- [Unique rapidities for admissible Lieb–Liniger labels](unique-repulsive-bethe-roots.md)

## Expansion

Identify the limit of the finite-ring grand potential per length with the continuum minimum. Establish completeness and multiplicities for the Bethe eigenstates in every particle sector before replacing a trace by a sum over labels. Prove convergence of the grand partition sum, control large particle numbers and rapidity tails uniformly at the exponential scale, and obtain upper and lower bounds from counts of label configurations approximating the admissible densities. The continuum minimization alone does not establish this limit.

## Sources

- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §8.1, (8.4)–(8.5).
- M. Takahashi, [*Thermodynamical Bethe Ansatz and Condensed Matter*](https://arxiv.org/pdf/cond-mat/9708087v1), lecture notes, arXiv:cond-mat/9708087v1 (1997), part 2, §3, (23) and the pressure after (24), for the continuum formula, not the spectral counting step.
- F. Franchini, [*An introduction to integrable techniques in one-dimensional quantum systems*](https://arxiv.org/pdf/1609.02100v1), lecture notes, arXiv:1609.02100v1 (2016), §2.9, (2.117) and (2.120)–(2.121).
- C. N. Yang and C. P. Yang, [*Thermodynamics of a One-Dimensional System of Bosons with Repulsive Delta-Function Interaction*](https://doi.org/10.1063/1.1664947), J. Math. Phys. 10 (1969), 1115–1122, Theorems 1–3 (not read; unverified) for thermal equilibrium.
- V. E. Korepin, N. M. Bogoliubov and A. G. Izergin, [*Quantum Inverse Scattering Method and Correlation Functions*](https://doi.org/10.1017/CBO9780511628832), Cambridge University Press (1993), Chapter I, §§3–8 (not read; unverified) for the thermodynamic Bethe ansatz.
