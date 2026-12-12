# Damped Kerr ringdown model

After merger the signal is modelled as a sum of exponentially damped sinusoids at the quasi-normal-mode frequencies of the remnant Kerr black hole. At fixed spin those frequencies scale inversely with the remnant mass ([mass scaling](../rotating-black-holes/kerr-quasinormal-frequency-mass-scaling.md)). The frequencies themselves come from a [perturbation eigenvalue problem](../rotating-black-holes/kerr-quasinormal-mode-frequencies.md); the closed-form fits used in practice are empirical approximations to its solutions.

Let $G, c > 0$. A *ringdown model* with start time $t_0$ is a finite sum, for $t \ge t_0$,

$$
h(t) = \sum_{k} A_k\, e^{-(t - t_0)/\tau_k} \cos\big(2\pi f_k (t - t_0) + \varphi_k\big), \qquad h(t) = 0 \text{ for } t < t_0 ,
$$

with amplitudes $A_k \ge 0$, phases $\varphi_k$, frequencies $f_k > 0$ and damping times $\tau_k > 0$, the index $k$ running over mode labels $(\ell, m, n)$. Write $Q_k = \pi f_k \tau_k$ for the quality factor. The model is a *Kerr ringdown* for a remnant $(M_f, \chi_f)$, $M_f > 0$, $\chi_f \in [0, 1)$, when $2\pi f_k - i/\tau_k = \omega_k(M_f, \chi_f)$ for every $k$, where $\omega_k$ is the [Kerr quasi-normal-mode frequency](../rotating-black-holes/kerr-quasinormal-mode-frequencies.md) with the label of $k$.

The model describes linear perturbations of the remnant. Its start time, the number of modes and overtones kept, and the onset of validity after merger are modelling choices, not consequences of the definition.

## Depends on

- [Kerr quasi-normal-mode frequencies](../rotating-black-holes/kerr-quasinormal-mode-frequencies.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Berti, Cardoso and Will fit the dimensionless frequency and quality factor of each mode by functions of the form $f_1 + f_2(1 - \chi)^{f_3}$ and $q_1 + q_2(1 - \chi)^{q_3}$ (their Appendix E, Eqs. (E1)–(E2)), on the spin range $0 \le \chi \le 0.99$, and remark that these can be inverted to give the spin and mass from a measured frequency and damping time. For the $(2,2,0)$ mode their Table VIII gives $F(\chi) = 1.5251 - 1.1568\,(1 - \chi)^{0.1292}$ and $\tilde Q(\chi) = 0.7000 + 1.4187\,(1 - \chi)^{-0.4990}$, with maximum percentage errors of $1.85\%$ for $F$ and $0.88\%$ for $\tilde Q$ against their numerical data. These figures describe the accuracy of the fits on the sampled data, not proved bounds for the Kerr spectrum or for extrapolation to larger spins. At $\chi = 0$ the fits give $F(0) = 0.3683$ and $\tilde Q(0) = 2.1187$; the rounded Schwarzschild frequency in their Table II, $GM\omega_{220}/c^3 \approx 0.3737 - 0.0890\,i$, gives $Q \approx 2.10$. Applied to a measured frequency and damping time, the fits give estimates of the remnant mass and spin; a second mode tests their consistency. The remnant mass and spin of a merger come from the [numerical-relativity coalescence problem](numerical-relativity-coalescence-problem.md) or from the [radiated energy balance](radiated-energy-and-remnant-mass-bound.md) together with spin estimates.

Let $F(\chi) = 1.5251 - 1.1568\,(1 - \chi)^{0.1292}$ and $\tilde Q(\chi) = 0.7000 + 1.4187\,(1 - \chi)^{-0.4990}$ on $[0, 1)$. Then $\tilde Q$ is a continuous, strictly increasing bijection from $[0, 1)$ onto $[2.1187, \infty)$, with inverse $\chi = 1 - \big((Q - 0.7000)/1.4187\big)^{-1/0.4990}$. Hence for $f > 0$ and $\tau > 0$ with $\pi f \tau \ge 2.1187$ there is exactly one pair $(M, \chi) \in (0, \infty) \times [0, 1)$ with $\tilde Q(\chi) = \pi f \tau$ and $2\pi G M f / c^3 = F(\chi)$.

## Sources

- E. W. Leaver, "An analytic representation for the quasi-normal modes of Kerr black holes", *Proceedings of the Royal Society of London A* 402 (1985), 285–298. [doi:10.1098/rspa.1985.0119](https://doi.org/10.1098/rspa.1985.0119)
- F. Echeverria, "Gravitational-wave measurements of the mass and angular momentum of a black hole", *Physical Review D* 40 (1989), 3194–3203. [doi:10.1103/PhysRevD.40.3194](https://doi.org/10.1103/PhysRevD.40.3194)
- E. Berti, V. Cardoso and C. M. Will, "Gravitational-wave spectroscopy of massive black holes with the space interferometer LISA", *Physical Review D* 73 (2006), 064030. [doi:10.1103/PhysRevD.73.064030](https://doi.org/10.1103/PhysRevD.73.064030); [arXiv:gr-qc/0512160v2](https://arxiv.org/abs/gr-qc/0512160v2), Eq. (2.1) (quality factor); Table II ($j=0$ numerical frequency); Appendix E, Eqs. (E1)–(E2) and Table VIII, row $m=2$, $n=0$ (the two fitted functions and their maximum percentage errors on $0\le j\le0.99$).
- E. Berti, V. Cardoso and A. O. Starinets, "Quasinormal modes of black holes and black branes", *Classical and Quantum Gravity* 26 (2009), 163001. [doi:10.1088/0264-9381/26/16/163001](https://doi.org/10.1088/0264-9381/26/16/163001); [arXiv:0905.2975v2](https://arxiv.org/abs/0905.2975v2), §5.3, symmetry (iii) and Eqs. (94)–(95), p. 38 (the replacement $m \to -m$, $\omega \to -\bar\omega$, and the positive-frequency convention).
