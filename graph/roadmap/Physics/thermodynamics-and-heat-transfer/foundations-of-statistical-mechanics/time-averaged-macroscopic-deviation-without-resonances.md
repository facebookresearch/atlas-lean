# Time-averaged macroscopic deviation for a Hamiltonian without resonances

For a finite-dimensional energy shell whose Hamiltonian has non-degenerate energy gaps, the long-time mean square deviation of the weight $\|P\psi_t\|^2$ of a subspace from a reference value $d/D$ (the dimension fraction when $d = \operatorname{rank} P$) is bounded, for every unit initial vector, by the sum of the maximum squared off-diagonal modulus (zero in dimension one) and the maximum squared deviation of a diagonal entry from $d/D$ in the energy eigenbasis.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D \ge 1$ and $H$ an operator on $\mathcal H$ with orthonormal eigenbasis $\varphi_1, \dots, \varphi_D$ and real eigenvalues $E_1, \dots, E_D$ (which implies $H$ is self-adjoint). Say that $H$ has no resonances if

$$
E_\alpha - E_\beta \neq E_{\alpha'} - E_{\beta'} \quad \text{unless } (\alpha = \alpha' \text{ and } \beta = \beta') \text{ or } (\alpha = \beta \text{ and } \alpha' = \beta') .
$$

Taking $\alpha' = \beta'$ shows that the eigenvalues are then pairwise distinct. Let $P$ be an orthogonal projection on $\mathcal H$ and $d \in \mathbb{N}$ any natural number (for instance $d = \operatorname{rank} P$), write $P_{\alpha\beta} = \langle \varphi_\alpha, P \varphi_\beta \rangle$, and let

$$
F(H, P) = \max_{\alpha \neq \beta} |P_{\alpha\beta}|^2 + \max_{\alpha} \Big( P_{\alpha\alpha} - \frac{d}{D} \Big)^2 ,
$$

with the first maximum read as $0$ when $D = 1$. For a unit vector $\psi_0$ let $\psi_t = e^{-itH} \psi_0$ and $c_\alpha = \langle \varphi_\alpha, \psi_0 \rangle$. If $H$ has no resonances, then:

1. $\displaystyle \lim_{T \to \infty} \frac1T \int_0^T \|P \psi_t\|^2 \, dt = \sum_\alpha |c_\alpha|^2 P_{\alpha\alpha}$;
2. the limit below exists and

$$
\lim_{T \to \infty} \frac1T \int_0^T \Big( \|P \psi_t\|^2 - \frac{d}{D} \Big)^2 dt = \Big( \sum_\alpha |c_\alpha|^2 \Big( P_{\alpha\alpha} - \frac{d}{D} \Big) \Big)^2 + \sum_{\alpha \neq \beta} |c_\alpha|^2 |c_\beta|^2 |P_{\alpha\beta}|^2 \le F(H, P) .
$$

The bound holds for every initial state, including states far from equilibrium; this uniformity is what von Neumann's quantum ergodic theorem needs. Units with $\hbar = 1$ are used; restoring $\hbar$ rescales time only.

## Expansion

Expanding in the eigenbasis, $X(t) = \|P\psi_t\|^2 - d/D = a + \sum_{\alpha \neq \beta} z_{\alpha\beta} e^{i(E_\alpha - E_\beta)t}$ with $a = \sum_\alpha |c_\alpha|^2 (P_{\alpha\alpha} - d/D)$ real and $z_{\alpha\beta} = \overline{c_\alpha} c_\beta P_{\alpha\beta}$, using $\sum_\alpha |c_\alpha|^2 = 1$. The time average of $e^{i\omega t}$ is $1$ if $\omega = 0$ and $0$ otherwise. Since the eigenvalues are distinct, the linear terms average to zero, which gives part 1. In $X(t)^2$ the term with indices $(\alpha, \beta), (\alpha', \beta')$, both off-diagonal, survives only if $E_\alpha - E_\beta = E_{\beta'} - E_{\alpha'}$, which without resonances forces $(\alpha', \beta') = (\beta, \alpha)$, and then $z_{\alpha\beta} z_{\beta\alpha} = |c_\alpha|^2 |c_\beta|^2 |P_{\alpha\beta}|^2$. The bound follows from $a^2 \le \max_\alpha (P_{\alpha\alpha} - d/D)^2$ (a weighted average) and $\sum_{\alpha \neq \beta} |c_\alpha|^2 |c_\beta|^2 \le 1$. The needed lemma is the time average of a finite trigonometric sum.

Statement prerequisites:

- [Time evolution by a Hermitian Hamiltonian is unitary](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

Proof prerequisites:

- [Time evolution by a Hermitian Hamiltonian is unitary](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, §2.3, Eqs. (72)–(78), with the bound at (79)–(82) (the translation's numbering). [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, equations (15)–(20); arXiv:1003.2129v2. [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
