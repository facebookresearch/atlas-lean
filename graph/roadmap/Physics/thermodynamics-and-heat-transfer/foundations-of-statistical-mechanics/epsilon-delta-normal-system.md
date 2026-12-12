# ε-δ′-normal system

A finite-dimensional quantum system with a fixed decomposition into macroscopic subspaces is ε-δ′-normal when, outside a set of times of upper density at most δ′, every macroscopic observable has expectation close to its microcanonical value, relative to the observable's microcanonical size.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D \ge 1$, $H$ a self-adjoint operator on $\mathcal H$, and $\mathcal D = \{\mathcal H_\nu\}_{\nu = 1}^{n}$ an orthogonal decomposition of $\mathcal H$ into subspaces of dimensions $d_\nu \ge 1$ with orthogonal projections $P_\nu$. Let $\rho_{mc} = I/D$, let $\psi_0$ be a unit vector and $\psi_t = e^{-itH}\psi_0$. A macroscopic observable is a real-linear combination $A = \sum_\nu a_\nu P_\nu$, $a_\nu \in \mathbb R$; for $A \neq 0$, $\operatorname{tr}(\rho_{mc} A^2) = \sum_\nu a_\nu^2 d_\nu / D > 0$.

For $\varepsilon, \delta' > 0$, the system $(\mathcal H, H, \mathcal D, \psi_0)$ is $\varepsilon$-$\delta'$-normal if the set $B$ of $t \ge 0$ at which

$$
\big| \langle \psi_t, A \psi_t \rangle - \operatorname{tr}(\rho_{mc} A) \big| < \varepsilon \sqrt{\operatorname{tr}(\rho_{mc} A^2)} \quad \text{for every nonzero } A = \textstyle\sum_\nu a_\nu P_\nu
$$

fails has upper density at most $\delta'$ in $[0, \infty)$:

$$
\limsup_{T \to \infty} \frac{\lambda\big(B \cap [0, T]\big)}{T} \le \delta',
$$

where $\lambda$ is Lebesgue measure.

This is the reading here of "for $(1-\delta')$-most $t$" in Goldstein, Lebowitz, Tumulka and Zanghì's Definition 1. They state the inequality for every real-linear combination $A$, including $A = 0$. This page excludes $A = 0$: both sides would vanish, giving the false strict inequality $0 < 0$.

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

None.

## Sources

- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, [Appendix A of arXiv:1003.2129v2](https://arxiv.org/abs/1003.2129v2): Definition 1 and Eq. (73), p. 26, which state the condition for every real-linear combination $A$, with no exception for zero; the definition above restricts it to nonzero $A$ and reads "most $t$" as an upper-density bound. [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
