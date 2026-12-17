# Subag's pair-complexity exponential-rate upper bound

The expected number of pairs of pure spherical $p$-spin critical points in prescribed energy and overlap windows has an explicit exponential upper bound obtained from the two-point Kac–Rice determinant formula.

Let $p\ge3$. For $r\in(-1,1)$, let $\Sigma_U(r)$ be the conditional value covariance. Let $\mu_{\mathrm{sc}}$ be the semicircle law on $[-2,2]$ and set

$$
\Omega(x)=\int_{-2}^2\log|\lambda-x|\,\mu_{\mathrm{sc}}(d\lambda).
$$

This is Subag's $[-2,2]$ normalization. If $\Omega_{\mathrm{fold}}$ is the potential on $[-\sqrt2,\sqrt2]$ used on the folder's GOE-potential page, then

$$
\Omega(x)=\Omega_{\mathrm{fold}}(x/\sqrt2)+\tfrac12\log2.
$$

Define

$$
\begin{aligned}
\Psi_p(r,u_1,u_2)={}&1+\log(p-1)
+\frac12\log\!\left(\frac{1-r^2}{1-r^{2p-2}}\right)\\
&-\frac12(u_1,u_2)\Sigma_U(r)^{-1}(u_1,u_2)^{\mathsf T}
+\Omega\!\left(\sqrt{\frac p{p-1}}u_1\right)
+\Omega\!\left(\sqrt{\frac p{p-1}}u_2\right),
\end{aligned}
$$

and write $\Psi_p(r,u)=\Psi_p(r,u,u)$.

**Theorem (Subag, 2017, Theorem 5).** If $B\subset\mathbb R$ and $I\subset(-1,1)$ are finite unions of non-degenerate open intervals, then

$$
\limsup_{N\to\infty}\frac1N\log
\mathbb E[[\operatorname{Crt}_N(B,I)]_2]
\le\sup_{r\in I}\sup_{u_1,u_2\in B}\Psi_p(r,u_1,u_2).
$$

## Depends on

- [Subag's refined two-point Kac–Rice determinant formula](subag-two-point-kac-rice.md): the expected overlap-restricted ordered-pair count
- [Subag's conditional correlated Hessian-pair law](subag-correlated-hessian-pair.md): the correlated shifted-GOE determinants
- [Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses](../auffinger-ben-arous-cerny-annealed-complexity.md): $\Theta_p$, $E_0(p)$, and $E_\infty(p)$
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](../goe-determinant-representation-and-semicircle-potential.md): the rescaled semicircle logarithmic potential

## Proof depends on

- [Ben Arous–Guionnet large deviation principle](../../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): the speed-$N^2$ empirical spectral-measure large deviation principle
- [Varadhan's integral lemma: upper bound](../../../../Probability/large-deviations/varadhan-s-integral-lemma/limsup-log-lintegral-exp-le.md): passage from the determinant integral to the rate supremum
- [Subag's refined two-point Kac–Rice determinant formula](subag-two-point-kac-rice.md): conversion of the determinant bound into the pair-rate estimate

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Eq. (2.5) and Theorem 5, Eq. (3.4).
