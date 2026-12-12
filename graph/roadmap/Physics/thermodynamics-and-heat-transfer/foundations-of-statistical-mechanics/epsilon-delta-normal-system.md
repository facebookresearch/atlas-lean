# ε-δ′-normal system

A finite-dimensional quantum system with a fixed decomposition into macroscopic subspaces is ε-δ′-normal when, outside a set of times of upper density at most δ′, every macroscopic observable has expectation close to its microcanonical value, relative to the observable's microcanonical size.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D$, $H$ a self-adjoint operator on $\mathcal H$ without resonances (as in [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md)) with eigenbasis $\varphi_\alpha$, and $\mathcal D = \{\mathcal H_\nu\}_{\nu = 1}^{n}$ an orthogonal decomposition of $\mathcal H$ into subspaces of dimensions $d_\nu \ge 1$ with projections $P_\nu$. Let $\rho_{mc} = I/D$ and $\psi_t = e^{-itH}\psi_0$. For $\varepsilon, \delta' > 0$ the system is $\varepsilon$-$\delta'$-normal if the set of $t \ge 0$ at which

$$
\big| \langle \psi_t, A \psi_t \rangle - \operatorname{tr}(\rho_{mc} A) \big| < \varepsilon \sqrt{\operatorname{tr}(\rho_{mc} A^2)} \quad \text{for every nonzero } A = \textstyle\sum_\nu a_\nu P_\nu,\ a_\nu \in \mathbb{R},
$$

fails has upper density at most $\delta'$ in $[0, \infty)$. This is the interpretation here of “for $(1-\delta')$-most $t$” in Definition 1. Goldstein, Lebowitz, Tumulka and Zanghì state Eq. (73) for **every** real-linear combination $A$, including $A=0$. This page excludes $A=0$: both sides would vanish, giving the false strict inequality $0<0$. For $A \neq 0$, $\operatorname{tr}(\rho_{mc} A^2) = \sum_\nu a_\nu^2 d_\nu / D > 0$. Let $\varepsilon, \delta, \delta' > 0$.

Here $\psi_0$ is a unit vector, and the upper density of a measurable set $B \subseteq [0, \infty)$ is $\limsup_{T \to \infty} \lambda\big(B \cap [0, T]\big)/T$, with $\lambda$ Lebesgue measure.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)

## Proof depends on

None.

## Sources

- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, [Appendix A of arXiv:1003.2129v2](https://arxiv.org/abs/1003.2129v2): Definition 1 and Eq. (73), p. 26, which state the condition for every real-linear combination $A$, with no exception for zero; the definition above restricts it to nonzero $A$ and reads the source's for-most-times clause as an upper-density bound. [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
