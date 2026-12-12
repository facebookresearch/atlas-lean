# Normality from small energy-basis matrix elements

This is the deterministic half of von Neumann's quantum ergodic theorem. For a Hamiltonian without resonances, if each macroscopic projection has small off-diagonal matrix elements and nearly uniform diagonal matrix elements in the energy eigenbasis, then every initial wave function spends most of the long run with macroscopic probabilities close to their microcanonical values. Goldstein, Lebowitz, Tumulka and Zanghì call this normal typicality.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D$, $H$ a self-adjoint operator on $\mathcal H$ without resonances (as in [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md)) with orthonormal eigenbasis $\varphi_1, \dots, \varphi_D$, and $\mathcal D = \{\mathcal H_\nu\}_{\nu = 1}^{n}$ an orthogonal decomposition of $\mathcal H$ into subspaces of dimensions $d_\nu \ge 1$ with projections $P_\nu$. Let $\varepsilon, \delta' > 0$. If for every $\nu$

$$
\max_{\alpha \neq \beta} |\langle \varphi_\alpha, P_\nu \varphi_\beta \rangle|^2 + \max_\alpha \Big( \langle \varphi_\alpha, P_\nu \varphi_\alpha \rangle - \frac{d_\nu}{D} \Big)^2 < \varepsilon^2 \, \frac{d_\nu}{nD} \, \frac{\delta'}{n},
$$

then for every unit vector $\psi_0$ the system is [$\varepsilon$-$\delta'$-normal](epsilon-delta-normal-system.md).

Von Neumann's companion quantum H-theorem is a much weaker statement than Boltzmann's.

## Depends on

- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)
- [ε-δ′-normal system](epsilon-delta-normal-system.md)

## Proof depends on

- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)
- [Schwarz bound for the deviation of a macroscopic observable](macroscopic-deviation-schwarz-bound.md)
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Remarks

For a Hamiltonian without resonances on a finite-dimensional energy shell, and for most decompositions of the shell into large macroscopic subspaces, every initial wave function spends most of the long run with macroscopic probabilities close to their microcanonical values. Goldstein, Lebowitz, Tumulka and Zanghì call this normal typicality.

Part 1 is close to ready: for $A = \sum_\nu a_\nu P_\nu$, Cauchy–Schwarz with weights $d_\nu / D$ gives, for every nonzero $A$, $|\langle \psi_t, A\psi_t \rangle - \operatorname{tr}(\rho_{mc} A)|^2 \le \operatorname{tr}(\rho_{mc} A^2) \sum_\nu (D/d_\nu) x_\nu(t)^2$ with $x_\nu(t) = \|P_\nu\psi_t\|^2 - d_\nu/D$. By [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md) and the hypothesis, the long-time average of $\sum_\nu (D/d_\nu) x_\nu^2$ is below $\varepsilon^2 \delta'/n$, and Markov's inequality for the time average gives the density bound.

## Sources

- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, [Appendix A of arXiv:1003.2129v2](https://arxiv.org/abs/1003.2129v2): the first assertion of Theorem 1, p. 27, with the hypothesis in Eq. (75). [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, §2.3, Eqs. (72)–(85) (the translation's numbering), where the time average of the squared deviation is bounded uniformly in the initial state. [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
