# Subag's refined two-point Kac–Rice determinant formula

The expected number of ordered pairs of critical points of a pure spherical $p$-spin Hamiltonian whose overlap lies in a prescribed set is an explicit one-dimensional integral over the overlap, with integrand given by the product of two correlated conditional-Hessian determinants.

Let $p\ge3$. For finite unions $B\subset\mathbb R$ and $I\subset(-1,1)$ of non-degenerate open intervals, use the pair counter $[\operatorname{Crt}_N(B,I)]_2$ from the two-point Kac–Rice page. For $r\in(-1,1)$, let

$$
(U_1(r),U_2(r))\sim N(0,\Sigma_U(r))
$$

be independent of the centred Gaussian matrices $\widehat{\mathcal M}^{(i)}_{N-1}(r)$ in the conditional correlated Hessian-pair law, and let $\mathcal M^{(i)}_{N-1}(r,U_1,U_2)$ be the shifted matrices defined there.

**Lemma (Subag, 2017, Lemma 4).**

$$
\begin{aligned}
\mathbb E\bigl[[\operatorname{Crt}_N(B,I)]_2\bigr]
={}&C_N\int_I\mathcal G(r)^N\mathcal F(r)\\
&\quad\times\mathbb E\!\left[
\prod_{i=1}^2\left|\det\mathcal M^{(i)}_{N-1}(r,U_1(r),U_2(r))\right|
\mathbf1_{\{U_1(r),U_2(r)\in\sqrt N B\}}
\right]dr,
\end{aligned}
$$

where $\omega_n$ is the surface area of $S^{n-1}(1)$ and

$$
C_N=\omega_N\omega_{N-1}\left(\frac{(N-1)(p-1)}{2\pi}\right)^{N-1},
\qquad
\mathcal G(r)=\left(\frac{1-r^2}{1-r^{2p-2}}\right)^{1/2},
$$

$$
\mathcal F(r)=\mathcal G(r)^{-3}(1-r^{2p-2})^{-1/2}
\left(1-\left(pr^p-(p-1)r^{p-2}\right)^2\right)^{-1/2}.
$$

## Depends on

- [Two-point Kac–Rice on a fixed-overlap manifold](subag-two-point-kac-rice-on-overlap-manifold.md): the overlap integral before evaluating the joint laws
- [Conditional two-point gradient density and value law](subag-two-point-gradient-value-law.md): the density factor and $N(0,\Sigma_U(r))$ value law
- [Subag's conditional correlated Hessian-pair law](subag-correlated-hessian-pair.md): the determinant matrices $\mathcal M^{(i)}_{N-1}$

## Proof depends on

- [Two-point Kac–Rice on a fixed-overlap manifold](subag-two-point-kac-rice-on-overlap-manifold.md): coarea reduction to overlap $r$
- [Conditional two-point gradient density and value law](subag-two-point-gradient-value-law.md): substitution of the explicit gradient density
- [Subag's conditional correlated Hessian-pair law](subag-correlated-hessian-pair.md): substitution of the joint conditional Hessian law

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 4 and Eqs. (3.1)–(3.2).
