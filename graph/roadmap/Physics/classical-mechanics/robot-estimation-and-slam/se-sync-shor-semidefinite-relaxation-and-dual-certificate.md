# SE-Sync Shor semidefinite relaxation and global optimality certificate

Relaxing the Gram matrix $Z = R^\top R$ of the reduced rotation QCQP to the convex spectrahedron $\{Z \succeq 0 : Z_{ii} = I_d\}$ produces the Shor semidefinite program lower bound, and any candidate $\hat R \in \mathrm{SO}(d)^n$ whose certificate matrix $S(\hat R) = \tilde Q - \Lambda(\hat R)$ is positive semidefinite is certifiably globally optimal for the nonconvex $\mathrm{SE}(d)$ synchronization problem.

Let $\tilde Q \in \mathbb{R}^{dn \times dn}$ ($\tilde Q \succeq 0$) be the translationally eliminated SE-Sync data matrix on $n$ poses in dimension $d \in \{2, 3\}$. Consider the **Shor semidefinite relaxation (SDP)**:

$$
p_{\mathrm{SDP}}^\star = \min_{Z \in \mathbb{S}^{dn}} \; \operatorname{tr}(\tilde Q Z) \qquad \text{subject to} \quad Z \succeq 0,\quad Z_{ii} = I_d \;\; (i = 1, \dots, n),
$$

and its Lagrange dual over symmetric $d \times d$ block-diagonal multipliers $\Lambda = \operatorname{blkdiag}(\Lambda_1, \dots, \Lambda_n)$:

$$
d_{\mathrm{SDP}}^\star = \max_{\Lambda = \operatorname{blkdiag}(\Lambda_1, \dots, \Lambda_n)} \; \operatorname{tr}(\Lambda) \qquad \text{subject to} \quad \tilde Q - \Lambda \succeq 0.
$$

For any candidate rotation tuple $\hat R = [\hat R_1 \; \cdots \; \hat R_n] \in \mathrm{SO}(d)^n$, define the candidate block-diagonal multiplier $\Lambda(\hat R) = \operatorname{blkdiag}(\Lambda_1, \dots, \Lambda_n)$ by $\Lambda_i = \operatorname{sym}((\tilde Q \hat R^\top)_i \hat R_i)$ (where $\operatorname{sym}(A) = \frac{1}{2}(A + A^\top)$ and $(\tilde Q \hat R^\top)_i \in \mathbb{R}^{d \times d}$ is the $i$-th block row) and the **certificate matrix** $S(\hat R) = \tilde Q - \Lambda(\hat R)$.

**Theorem (SE-Sync duality and optimality certificate).**

1. **Weak and strong SDP duality.** $d_{\mathrm{SDP}}^\star = p_{\mathrm{SDP}}^\star$ and $p_{\mathrm{SDP}}^\star \le p_{\mathrm{MLE}}^\star$.

2. **Sufficient global optimality certificate.** If $\hat R \in \mathrm{SO}(d)^n$ satisfies the first-order Riemannian stationarity condition $S(\hat R)\hat R^\top = 0$ and the spectral certificate condition $S(\hat R) \succeq 0$, then $\hat Z = \hat R^\top \hat R$ solves the Shor SDP (Rosen et al., Appendix C). Since moreover $\hat R \in \mathrm{SO}(d)^n$, $p_{\mathrm{SDP}}^\star = p_{\mathrm{MLE}}^\star$ (zero duality gap) and $(\hat R, t^\star(\hat R))$ is a **certifiably globally optimal** solution of the nonconvex $\mathrm{SE}(d)$ synchronization problem (Rosen et al., Theorem 1).

**Proof.** Every feasible $R \in \mathrm{SO}(d)^n$ yields a feasible Gram matrix $Z = R^\top R \succeq 0$ with $Z_{ii} = R_i^\top R_i = I_d$, so $p_{\mathrm{SDP}}^\star \le p_{\mathrm{MLE}}^\star$; Slater's condition holds strictly at $Z = I_{dn} \succ 0$ and at $\Lambda = -I_{dn}$ (since $\tilde Q + I_{dn} \succ 0$), establishing strong SDP duality $d_{\mathrm{SDP}}^\star = p_{\mathrm{SDP}}^\star$. For part 2, if $S(\hat R) = \tilde Q - \Lambda(\hat R) \succeq 0$, then $\Lambda(\hat R)$ is dual-feasible, giving

$$
\operatorname{tr}\big(\Lambda(\hat R)\big) \le d_{\mathrm{SDP}}^\star \le p_{\mathrm{MLE}}^\star \le \operatorname{tr}\big(\tilde Q \hat R^\top \hat R\big).
$$

Moreover, $S(\hat R)\hat R^\top = 0$ implies

$$
\operatorname{tr}\big(\tilde Q \hat R^\top \hat R\big) - \operatorname{tr}\big(\Lambda(\hat R) \hat R^\top \hat R\big) = \operatorname{tr}\big(S(\hat R)\hat R^\top \hat R\big) = 0;
$$

since $(\hat R^\top \hat R)_{ii} = I_d$ gives $\operatorname{tr}(\Lambda Z) = \operatorname{tr}(\Lambda)$ (for $Z = \hat R^\top \hat R$), all inequalities collapse to equality, certifying global optimality of $\hat R$.

## Depends on

- [Translational Schur elimination in SE-Sync](translational-schur-elimination-in-se-sync.md)
- [Factored certificate gives a lower bound for the semidefinite program](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/factored-semidefinite-programming-lower-bound/factored-certificate-mem-lower-bounds.md)

## Proof depends on

- [Translational Schur elimination in SE-Sync](translational-schur-elimination-in-se-sync.md)
- [Factored certificate gives a lower bound for the semidefinite program](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/factored-semidefinite-programming-lower-bound/factored-certificate-mem-lower-bounds.md)
- [Strong duality under Slater's condition](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-eq-primal-value-of-slater.md)

## Sources

- D. M. Rosen, L. Carlone, A. S. Bandeira, and J. J. Leonard, *SE-Sync: A Certifiably Correct Algorithm for Synchronization over the Special Euclidean Group*, International Journal of Robotics Research 38(2–3) (2019), 95–125, [doi:10.1177/0278364918784361](https://doi.org/10.1177/0278364918784361), Shor SDP relaxation and dual optimality certification.
