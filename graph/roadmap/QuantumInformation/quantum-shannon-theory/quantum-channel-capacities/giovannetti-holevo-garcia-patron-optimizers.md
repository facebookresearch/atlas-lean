# Giovannetti–Holevo–García-Patrón: Gaussian optimizers for bosonic Gaussian channels

Giovannetti, Holevo and García-Patrón proved that for one-mode gauge-covariant bosonic Gaussian channels the minimum output entropy is attained by the vacuum and the energy-constrained classical capacity is achieved by Gaussian ensembles of coherent states.

**Theorem (Giovannetti–Holevo–García-Patrón, 2015).** Let $\Phi$ be a one-mode phase-insensitive (gauge-covariant) bosonic Gaussian channel, acting on a mode with annihilation operator $a$, and for $N \ge 0$ let $g(N) = (N+1)\log_2(N+1) - N \log_2 N$, with $0 \log_2 0 = 0$ so that $g(0) = 0$, be the entropy in bits of the thermal state with mean photon number $N$. Then the minimum output entropy of $\Phi$ (and of $\Phi^{\otimes n}$, per mode) is attained at the vacuum state, $S_{\min}(\Phi) = S(\Phi(|0\rangle\langle 0|))$, and the classical capacity of $\Phi$ in bits per channel use, under the input energy constraint that the average over the $n$ modes of $\mathrm{tr}(\rho\, a_j^{\dagger}a_j)$ is at most $E$, for $E \ge 0$, is

$$
C(\Phi, E) = g\bigl(N'(E)\bigr) - g\bigl(N_0\bigr),
$$

where $N'(E)$ is the mean photon number of the output of the thermal input with mean photon number $E$ and $N_0$ that of the output of the vacuum. For $E > 0$ this capacity is achieved by coherent states $|\alpha\rangle$ with $\alpha$ drawn from the circular Gaussian density $(\pi E)^{-1} e^{-|\alpha|^2/E}$ on $\mathbb{C}$, whose average is the thermal state of mean photon number $E$. For $E = 0$ the only admissible input is the vacuum, the modulation is the point mass at $\alpha = 0$, $N'(0) = N_0$ and $C(\Phi, 0) = 0$.

## Expansion

Every gauge-covariant one-mode Gaussian channel is a composition of a pure-loss channel followed by a quantum-limited amplifier, so the problem reduces to showing that the vacuum (and its tensor powers) minimizes the output entropy of tensor powers of the quantum-limited amplifier. The proof exploits the relation between the amplifier, its complementary channel and a weak conjugate pure-loss channel, together with a Gaussian-optimizer argument, to show that the minimum output entropy is additive and attained by the vacuum. The capacity formula then follows from the energy-constrained Holevo–Schumacher–Westmoreland theorem, since coherent-state ensembles with Gaussian modulation saturate the bound $S(\Phi(\bar\rho)) - S_{\min}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bosonic Gaussian channels, their classification and decomposition into loss and amplification.
- Complementary and weakly conjugate channels of Gaussian channels, and the minimum output entropy problem.
- The energy-constrained Holevo–Schumacher–Westmoreland capacity theorem.

## Depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)

## Proof depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)

## Sources

- V. Giovannetti, A. S. Holevo and R. García-Patrón, “A Solution of Gaussian Optimizer Conjecture for Quantum Channels”, *Communications in Mathematical Physics* 334(3) (2015), 1553–1571, [doi:10.1007/s00220-014-2150-6](https://doi.org/10.1007/s00220-014-2150-6) (the theorems that the vacuum minimizes the output entropy of tensor powers of gauge-covariant one-mode Gaussian channels and that coherent-state Gaussian ensembles attain the energy-constrained classical capacity, stated in the introduction).
