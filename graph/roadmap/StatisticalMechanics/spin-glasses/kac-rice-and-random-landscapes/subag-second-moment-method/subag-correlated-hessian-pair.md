# Subag's conditional correlated Hessian-pair law

At two points of overlap $r\in(-1,1)$, conditioning a pure spherical $p$-spin Hamiltonian on both values and both vanishing gradients produces two explicitly coupled, shifted Gaussian Hessians. Their upper-left blocks are correlated scaled-GOE matrices, while the remaining row and column form a rank-two perturbation.

Use the field, points, frame, functions $a_2,a_4,b_1,b_2$, and covariance $\Sigma_U(r)$ from the conditional two-point gradient and value law. In this page an $n\times n$ GOE matrix $X_n$ has

$$
\mathbb E[X_{ij}^2]=\frac1n\quad(i\ne j),
\qquad
\mathbb E[X_{ii}^2]=\frac2n,
$$

so its limiting semicircle law is supported on $[-2,2]$. Define

$$
a_1(r)=\frac1{p(1-r^{2p-2})},
\qquad
a_3(r)=\frac{-r^{p-1}}{p(1-r^{2p-2})},
$$

$$
b_3(r)=a_2(r)p^2(p-1)r^{2p-4}(1-r^2)(-(p-2)+pr^2),
$$

$$
\begin{aligned}
b_4(r)={}&p(p-1)r^{p-2}(1-r^2)\\
&-a_4(r)p^2(p-1)r^{2p-4}(1-r^2)(-(p-2)+pr^2).
\end{aligned}
$$

Let $\Sigma_Z(r)$ be the symmetric $2\times2$ matrix with

$$
\Sigma_{Z,11}=\Sigma_{Z,22}
=p(p-1)-a_1p^2(p-1)^2r^{2p-4}(1-r^2),
$$

$$
\begin{aligned}
\Sigma_{Z,12}=\Sigma_{Z,21}
={}&p(p-1)^2r^{p-1}-p(p-1)(p-2)r^{p-3}\\
&+a_3p^2(p-1)^2r^{2p-4}(1-r^2),
\end{aligned}
$$

where the functions on the right are evaluated at $r$. Let $\Sigma_Q(r)$ be symmetric with

$$
\begin{aligned}
\Sigma_{Q,11}=\Sigma_{Q,22}
={}&2p(p-1)-a_2(1-r^2)
\left[p(p-1)r^{p-3}(pr^2-(p-2))\right]^2\\
&-(b_3,b_4)\Sigma_U(r)^{-1}(b_3,b_4)^{\mathsf T},
\end{aligned}
$$

$$
\begin{aligned}
\Sigma_{Q,12}=\Sigma_{Q,21}
={}&p^4r^p-2p(p-1)(p^2-2p+2)r^{p-2}\\
&+p(p-1)(p-2)(p-3)r^{p-4}\\
&+a_4p^2r^{2p-6}(1-r^2)
\left(p^2r^2-(p-1)(p-2)\right)^2\\
&-(b_1+b_3,b_2+b_4)\Sigma_U(r)^{-1}
(b_2+b_4,b_1+b_3)^{\mathsf T}.
\end{aligned}
$$

Finally set

$$
m_1(r,u_1,u_2)=(b_3(r),b_4(r))\Sigma_U(r)^{-1}(u_1,u_2)^{\mathsf T},
\qquad
m_2(r,u_1,u_2)=m_1(r,u_2,u_1).
$$

**Lemma (Subag, 2017, Lemma 13).** With the same aligned frame as in the conditional gradient-value law, condition on

$$
f_N(\mathbf n)=u_1,
\quad f_N(\sigma(r))=u_2,
\quad \nabla f_N(\mathbf n)=\nabla f_N(\sigma(r))=0.
$$

Then

$$
\left(
\frac{\nabla^2f_N(\mathbf n)}{\sqrt{(N-1)p(p-1)}},
\frac{\nabla^2f_N(\sigma(r))}{\sqrt{(N-1)p(p-1)}}
\right)
\stackrel d=
\left(\mathcal M^{(1)}_{N-1},\mathcal M^{(2)}_{N-1}\right),
$$

where

$$
\mathcal M^{(i)}_{N-1}
=\widehat{\mathcal M}^{(i)}_{N-1}(r)
-\sqrt{\frac{p}{(N-1)(p-1)}}u_iI_{N-1}
+\frac{m_i(r,u_1,u_2)}{\sqrt{(N-1)p(p-1)}}e_{N-1,N-1},
$$

and

$$
\widehat{\mathcal M}^{(i)}_{N-1}(r)
=\begin{pmatrix}
\widehat G^{(i)}_{N-2}(r)&Z^{(i)}(r)\\
Z^{(i)}(r)^{\mathsf T}&Q^{(i)}(r)
\end{pmatrix}.
$$

The pair of upper-left blocks, the pair of columns, and the pair of bottom-right entries are mutually independent. Moreover:

1. $\sqrt{(N-1)/(N-2)}\,\widehat G^{(i)}_{N-2}(r)$ is GOE. If $\bar G,\bar G^{(1)},\bar G^{(2)}$ are independent and each has the same law as $\widehat G^{(i)}_{N-2}(r)$, then

    $$
    \widehat G^{(1)}_{N-2}(r)
    \stackrel d=\sqrt{1-|r|^{p-2}}\,\bar G^{(1)}
    +(\operatorname{sgn}r)^p\sqrt{|r|^{p-2}}\,\bar G,
    $$

    $$
    \widehat G^{(2)}_{N-2}(r)
    \stackrel d=\sqrt{1-|r|^{p-2}}\,\bar G^{(2)}
    +\sqrt{|r|^{p-2}}\,\bar G.
    $$

2. For each $j\le N-2$, the pair $(Z_j^{(1)}(r),Z_j^{(2)}(r))$ is independent of every other coordinate pair of the two columns and

    $$
    (Z_j^{(1)}(r),Z_j^{(2)}(r))
    \sim N\!\left(0,\frac{\Sigma_Z(r)}{(N-1)p(p-1)}\right).
    $$

3. The bottom-right entries satisfy

    $$
    (Q^{(1)}(r),Q^{(2)}(r))
    \sim N\!\left(0,\frac{\Sigma_Q(r)}{(N-1)p(p-1)}\right).
    $$

In particular, the pair is a correlated shifted-GOE pair plus perturbations supported on the last row and column, hence of rank at most $2$.

## Depends on

- [Conditional two-point gradient density and value law](subag-two-point-gradient-value-law.md): the aligned frame, $\Sigma_U(r)$, and the functions $a_2,a_4,b_1,b_2$
- [Conditional shifted-GOE Hessian law of the pure spherical p-spin model](../conditional-hessian-law-of-pure-spherical-p-spin.md): the one-point shifted-GOE marginal law
- [Gaussian conditioning (Schur complement)](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md): the conditional Gaussian mean and covariance formulas

## Proof depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): covariance differentiation for the joint Gaussian derivative array
- [Gaussian conditioning (Schur complement)](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md): successive conditioning on the gradients and values

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 13, Eq. (4.8), and Eqs. (10.1)–(10.3).
