# Weyl–Schouten theorem on local conformal flatness

Penrose (§19.7 (not read; unverified)) states the Weyl–Schouten theorem (with necessity also in Fefferman and Graham, Chapter 6, p. 57): a Riemannian $n$-manifold is locally conformally flat iff its Weyl tensor vanishes ($n \ge 4$) or its Cotton tensor vanishes ($n = 3$).

Let $n \ge 3$ and let $(M, g)$ be a smooth Riemannian manifold of dimension $n$, with Levi-Civita connection $\nabla$, Riemann tensor $\operatorname{Rm}$, Schouten tensor $P = \frac{1}{n - 2} \bigl( \operatorname{Ric} - \frac{S}{2(n - 1)} g \bigr)$ and Weyl tensor $W_g = \operatorname{Rm} - P \odot g$, with the conventions of the page on conformal invariance of the Weyl tensor. The **Cotton tensor** of $g$ is the covariant $3$-tensor

$$\operatorname{Cot}(X, Y, Z) = (\nabla_X P)(Y, Z) - (\nabla_Y P)(X, Z).$$

The metric $g$ is **locally conformally flat** if every point of $M$ has an open neighbourhood $U$ and a smooth function $\phi : U \to \mathbb{R}$ such that the metric $e^{2\phi} g$ on $U$ is flat, that is, has identically vanishing Riemann tensor; equivalently, around every point there are local coordinates $x^1, \dots, x^n$ in which $g = e^{2\psi} \sum_{i} (dx^i)^2$ for a smooth function $\psi$. Then:

1. If $n \ge 4$, $g$ is locally conformally flat if and only if $W_g = 0$ on $M$.
2. If $n = 3$, then $W_g = 0$ on $M$ for every $g$, and $g$ is locally conformally flat if and only if $\operatorname{Cot} = 0$ on $M$.

## Remarks

The source's claims beyond the statement above. Fefferman and Graham (*The Ambient Metric*, Chapter 7, Proposition 7.1, p. 64) treat locally conformally flat pseudo-Riemannian metrics of arbitrary signature $(p, q)$, and Penrose (§19.7 (not read; unverified)) states that a four-dimensional Lorentzian spacetime is locally conformally flat exactly when its Weyl tensor vanishes.

## Depends on

- [Conformal invariance of the Weyl tensor](weyl-tensor-conformal-invariance.md)
- [Riemann curvature endomorphism](../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Schouten](../curvature-of-riemannian-manifolds/schouten.md)
- [Weyl](../curvature-of-riemannian-manifolds/weyl.md)

## Proof depends on

- [Conformal invariance of the Weyl tensor](weyl-tensor-conformal-invariance.md)
- [Riemann curvature endomorphism](../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Schouten](../curvature-of-riemannian-manifolds/schouten.md)
- [Weyl](../curvature-of-riemannian-manifolds/weyl.md)
- [The Weyl tensor vanishes in dimension three](../curvature-of-riemannian-manifolds/weyl-eq-zero-of-finrank-eq-three.md)

## Expansion

This node is to be broken down. A complete expansion needs the following prerequisites, each as its own page.

1. **Flat metrics.** A smooth Riemannian metric has identically vanishing Riemann tensor if and only if it is locally isometric to Euclidean space $\mathbb{R}^n$ (local existence of parallel orthonormal frames, by the Frobenius theorem).
2. **Necessity.** Flat metrics have $W = 0$ and $P = 0$, so by the conformal invariance of the Weyl tensor a locally conformally flat metric has $W_g = 0$; for $n = 3$, the conformal transformation law of the Cotton tensor (it changes by a term linear in $W_g$ and $d\phi$) shows that $\operatorname{Cot}$ is conformally invariant when $n = 3$, so it vanishes for locally conformally flat metrics.
3. **The divergence identity.** From the second Bianchi identity, the divergence of the Weyl tensor is $(n - 3)$ times the Cotton tensor (with an index convention fixed on the page); so $W_g = 0$ forces $\operatorname{Cot} = 0$ when $n \ge 4$.
4. **Sufficiency via an integrable PDE.** By the transformation law $\hat P = P - \nabla d\phi + d\phi \otimes d\phi - \frac{1}{2} |d\phi|^2 g$, the metric $e^{2\phi} g$ is flat exactly when $\hat P = 0$ (given $W_g = 0$), which is the first-order system $\nabla \beta = P + \beta \otimes \beta - \frac{1}{2} |\beta|^2 g$, $d\phi = \beta$, for a one-form $\beta$. Its integrability condition, by the Frobenius theorem for overdetermined first-order systems, is exactly $\operatorname{Cot} = 0$ together with $W_g = 0$, which gives local solutions.
5. **Pseudo-Riemannian version.** A Lorentzian or general pseudo-Riemannian version, as in the remarks, needs pseudo-Riemannian prerequisites: the Levi-Civita connection and the Riemann, Ricci, Schouten and Weyl tensors of an indefinite metric, the conformal invariance of the Weyl tensor in that setting, and local flatness of metrics of signature $(p, q)$.
6. **Dimension two (excluded here).** Every surface is locally conformally flat by the existence of isothermal coordinates, a different and analytic theorem; it belongs on its own page.

## Sources

- C. Fefferman and C. R. Graham, *The Ambient Metric*, Annals of Mathematics Studies 178, Princeton University Press, 2012 ([arXiv:0710.0919v2](https://arxiv.org/abs/0710.0919v2)), Chapter 6, p. 57 (Cotton transformation and vanishing for locally conformally flat metrics) and Chapter 7, Propositions 7.1–7.2, pp. 64–66.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §19.7 (not read; unverified).
