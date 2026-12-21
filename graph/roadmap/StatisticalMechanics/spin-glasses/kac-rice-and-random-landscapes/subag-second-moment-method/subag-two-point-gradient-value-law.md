# Conditional two-point gradient density and value law

At two unit-sphere points of overlap $r\in(-1,1)$, one can choose aligned tangent frames for which the joint zero-gradient density and the conditional Gaussian law of the two field values are explicit.

Let $f_N$, $\mathbf n$, and $\sigma(r)$ be as on the two-point Kac–Rice page. Put

$$
a_2(r)=\frac{1}{p\left[1-\left(r^p-(p-1)r^{p-2}(1-r^2)\right)^2\right]},
$$

$$
a_4(r)=\frac{-r^p+(p-1)r^{p-2}(1-r^2)}{p\left[1-\left(r^p-(p-1)r^{p-2}(1-r^2)\right)^2\right]},
$$

$$
b_1(r)=-p+a_2(r)p^3r^{2p-2}(1-r^2),
\qquad
b_2(r)=-pr^p-a_4(r)p^3r^{2p-2}(1-r^2),
$$

and

$$
\Sigma_U(r):=-\frac1p
\begin{pmatrix}
b_1(r)&b_2(r)\\
b_2(r)&b_1(r)
\end{pmatrix}.
$$

**Lemma (Subag, 2017, Lemma 12).** There is a piecewise smooth orthonormal frame $E=(E_i)_{i=1}^{N-1}$ with the following properties. Let

$$
P_{\mathbf n}(x_1,\ldots,x_N)=(x_1,\ldots,x_{N-1}),
$$

choose $\theta\in[-\pi/2,\pi/2]$ with $\sin\theta=r$, and define Subag's rotation by

$$
R_\theta(x_1,\ldots,x_N)=
(x_1,\ldots,x_{N-2},
\sin\theta\,x_{N-1}+\cos\theta\,x_N,
-\cos\theta\,x_{N-1}+\sin\theta\,x_N).
$$

This rotation maps $\mathbf n$ to $\sigma(r)$, while $R_{-\theta}$ maps $\sigma(r)$ to $-\mathbf n$. The restrictions of $P_{\mathbf n}$ near $\mathbf n$ and $P_{\mathbf n}\circ R_{-\theta}$ near $\sigma(r)$ are the two coordinate charts, both with coordinate value $0$ at the distinguished point. Construct $E$ by parallel transport from their coordinate bases; the Christoffel symbols vanish at the chart origins, so the Riemannian first and second derivatives there agree with the coordinate derivatives. For this frame,

$$
\begin{aligned}
&\varphi_{\nabla f_N(\mathbf n),\nabla f_N(\sigma(r))}(0,0)\\
&\qquad=(2\pi p)^{-(N-1)}(1-r^{2p-2})^{-(N-2)/2}
\left(1-\left(pr^p-(p-1)r^{p-2}\right)^2\right)^{-1/2}.
\end{aligned}
$$

Conditionally on $\nabla f_N(\mathbf n)=\nabla f_N(\sigma(r))=0$,

$$
\bigl(f_N(\mathbf n),f_N(\sigma(r))\bigr)\sim N(0,\Sigma_U(r)).
$$

## Depends on

- [Two-point Kac–Rice on a fixed-overlap manifold](subag-two-point-kac-rice-on-overlap-manifold.md): the two gradients and field values at overlap $r$
- [Gaussian conditioning (Schur complement)](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md): conditional mean and covariance of a Gaussian block vector

## Proof depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): differentiation of the covariance $\langle\sigma,\sigma'\rangle^p$
- [Gaussian conditioning (Schur complement)](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/cond-distrib-multivariate-gaussian.md): the Schur-complement covariance $\Sigma_U(r)$

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 12 and Eq. (4.6), $\Sigma_U$ in Eq. (10.1), and Appendix II's frame construction in Lemma 30.
