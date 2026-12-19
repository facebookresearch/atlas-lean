# Translational Schur elimination in SE-Sync

Because translations $t_1, \dots, t_n \in \mathbb{R}^d$ enter the SE-Sync maximum-likelihood objective purely quadratically and without constraints, minimizing over $t$ analytically via the pseudoinverse of the weighted graph Laplacian $L_\tau$ reduces $\mathrm{SE}(d)$ synchronization to an exact pure-rotation QCQP $\min_{R \in \mathrm{SO}(d)^n} \operatorname{tr}(\tilde Q R^\top R)$ with $\tilde Q \succeq 0$.

In the SE-Sync maximum-likelihood problem on a connected graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with edge weights $\kappa_{ij} > 0, \tau_{ij} > 0$, write the stacked rotation block $R = [R_1 \; \cdots \; R_n] \in \mathbb{R}^{d \times dn}$ and translation block $t = [t_1 \; \cdots \; t_n] \in \mathbb{R}^{d \times n}$. Let $L_\tau = B \Omega_\tau B^\top \in \mathbb{R}^{n \times n}$ be the weighted graph Laplacian (where $B \in \mathbb{R}^{n \times |\mathcal{E}|}$ is the incidence matrix and $\Omega_\tau = \operatorname{diag}(\tau_e) \succ 0$), let $V \in \mathbb{R}^{dn \times n}$ be the linear coupling matrix encoding the linear translation–rotation cross term $\operatorname{tr}(t V^\top R^\top)$, and let $Q_R = L_G^\rho + \Sigma_\tau \in \mathbb{R}^{dn \times dn}$ assemble the rotational connection Laplacian and the block-diagonal matrix $\Sigma_\tau = \operatorname{blkdiag}(\Sigma_1, \dots, \Sigma_n)$ with $\Sigma_i = \sum_{j : (i,j) \in \mathcal{E}} \tau_{ij}\, \tilde t_{ij} \tilde t_{ij}^\top$, so that for every $R \in \mathbb{R}^{d \times dn}$ and $t$ the objective equals

$$
\operatorname{tr}\!\left(\begin{bmatrix} Q_R & -V \\ -V^\top & L_\tau \end{bmatrix} \begin{bmatrix} R^\top \\ t^\top \end{bmatrix} \begin{bmatrix} R & t \end{bmatrix}\right).
$$

**Theorem (Rosen–Carlone–Bandeira–Leonard, 2019).**

1. **Exact optimal translation recovery.** For any fixed $R \in \mathrm{SO}(d)^n$, the translation objective is minimized (uniquely up to a global translation $t_i \mapsto t_i + c$) by $t^\star(R) = R V L_\tau^\dagger$, where $L_\tau^\dagger$ is the Moore–Penrose pseudoinverse of $L_\tau$.

2. **Reduced pure-rotation QCQP.** Substituting $t^\star(R)$ yields the exact reduced optimization problem

    $$
    p_{\mathrm{MLE}}^\star = \min_{R \in \mathrm{SO}(d)^n} \; \operatorname{tr}\big(\tilde Q\, R^\top R\big), \qquad \tilde Q = Q_R - V L_\tau^\dagger V^\top \in \mathbb{R}^{dn \times dn},
    $$

    where the generalized Schur complement $\tilde Q$ is symmetric positive semidefinite.

**Proof.** Because $\mathcal{G}$ is connected and $\tau_e > 0$, $\ker L_\tau = \operatorname{span}\{\mathbf{1}_n\}$. Moreover, the cross term $\operatorname{tr}(t V^\top R^\top)$ (summing $(t_j - t_i)^\top R_i \tilde t_{ij}$) is invariant under any uniform translation $t \mapsto t + c \mathbf{1}_n^\top$, forcing $V \mathbf{1}_n = 0$ (equivalently $\mathbf{1}_n^\top V^\top = 0$), so $\operatorname{range}(V^\top) \subseteq (\ker L_\tau)^\perp$, which equals $\operatorname{range}(L_\tau)$. Differentiating the quadratic in $t$ yields the normal equation $L_\tau t^\top = V^\top R^\top$, which is always consistent and solved by $t^\top = L_\tau^\dagger V^\top R^\top$ (unique modulo $\mathbf{1}_n c^\top$). Substituting $t^\top = L_\tau^\dagger V^\top R^\top$ reduces the quadratic form to $\operatorname{tr}((Q_R - V L_\tau^\dagger V^\top) R^\top R)$. Because the original sum-of-squares objective is nonnegative for every $(R, t)$, its infimum over $t$ is nonnegative for every $R \in \mathbb{R}^{d \times dn}$, proving $\tilde Q \succeq 0$.

## Depends on

- [Pose-graph synchronization QCQP under Langevin and Gaussian noise](chordal-and-langevin-pose-graph-synchronization-qcqp.md)
- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Pose-graph synchronization QCQP under Langevin and Gaussian noise](chordal-and-langevin-pose-graph-synchronization-qcqp.md)
- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Sources

- D. M. Rosen, L. Carlone, A. S. Bandeira, and J. J. Leonard, *SE-Sync: A Certifiably Correct Algorithm for Synchronization over the Special Euclidean Group*, International Journal of Robotics Research 38(2–3) (2019), 95–125, [doi:10.1177/0278364918784361](https://doi.org/10.1177/0278364918784361), analytical elimination of translations via the weighted Laplacian pseudoinverse.
