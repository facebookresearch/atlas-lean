# Two-point Kac–Rice on a fixed-overlap manifold

For a pure spherical $p$-spin field, the expected number of ordered critical-point pairs with overlap in a set $I$ is a one-dimensional overlap integral of the joint gradient density times the conditional product of the two Hessian determinants.

Let $p\ge3$, let $f_N(\sigma)=N^{-1/2}H_{N,p}(\sqrt N\,\sigma)$ on $S^{N-1}(1)$, let $\mathbf n=(0,\ldots,0,1)$, and let

$$
\sigma(r)=(0,\ldots,0,\sqrt{1-r^2},r).
$$

For finite unions $B\subset\mathbb R$ and $I\subset(-1,1)$ of non-degenerate open intervals, let $[\operatorname{Crt}_N(B,I)]_2$ count ordered critical-point pairs whose two field values lie in $\sqrt N B$ and whose overlap lies in $I$.

**Lemma (Subag, 2017, Lemma 11).** For any piecewise smooth orthonormal frame $E$ on $S^{N-1}(1)$,

$$
\begin{aligned}
\mathbb E\bigl[[\operatorname{Crt}_N(B,I)]_2\bigr]
={}&\omega_N\omega_{N-1}((N-1)p(p-1))^{N-1}
\int_I (1-r^2)^{(N-3)/2}\\
&\quad\times \varphi_{\nabla f_N(\mathbf n),\nabla f_N(\sigma(r))}(0,0)\\
&\quad\times\mathbb E\!\left[
\left|\det\frac{\nabla^2 f_N(\mathbf n)}{\sqrt{(N-1)p(p-1)}}\right|
\left|\det\frac{\nabla^2 f_N(\sigma(r))}{\sqrt{(N-1)p(p-1)}}\right|
\mathbf 1_{\{f_N(\mathbf n),f_N(\sigma(r))\in\sqrt N B\}}
\,\middle|\,
\nabla f_N(\mathbf n)=\nabla f_N(\sigma(r))=0
\right]dr.
\end{aligned}
$$

Here $\varphi$ is the joint density of the two gradients. The proof applies the manifold, vector-valued Kac–Rice theorem to the fixed-overlap-pair manifold and then uses the coarea formula to integrate over $r$.

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): the normalized field and critical-point counts
- [Riemannian gradient and Hessian on the sphere](../riemannian-gradient-and-hessian-on-the-sphere.md): the two gradients and Hessians

## Proof depends on

- [Kac–Rice formula for zeros of a vector field on a manifold](kac-rice-zeros-vector-field-on-manifold.md): the dimension-matched vector-field zero-counting theorem applied to the paired gradients

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Lemma 11, Eq. (4.4), §4.1, and Appendix III.
