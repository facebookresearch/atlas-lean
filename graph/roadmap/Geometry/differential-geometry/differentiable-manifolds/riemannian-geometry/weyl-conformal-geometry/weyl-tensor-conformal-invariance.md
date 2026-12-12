# Conformal invariance of the Weyl tensor

On a Riemannian manifold of dimension $n \ge 3$, the Weyl curvature tensor with one index raised, $C^\rho{}_{\sigma\mu\nu}$, is unchanged when the metric $g$ is replaced by a conformally related metric $e^{2\phi} g$; equivalently, the fully covariant Weyl tensor is multiplied by $e^{2\phi}$.

Let $n \ge 3$, let $M$ be a smooth manifold of dimension $n$, and let $g$ be a smooth Riemannian metric on $M$ with Levi-Civita connection $\nabla$. Use the curvature conventions

$$R(X, Y) Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z, \qquad \operatorname{Rm}(X, Y, Z, W) = g(R(X, Y) Z, W),$$

let $\operatorname{Ric}(Y, Z)$ be the trace of $X \mapsto R(X, Y) Z$, let $S = \operatorname{tr}_g \operatorname{Ric}$ be the scalar curvature, and let

$$P = \frac{1}{n - 2} \Bigl( \operatorname{Ric} - \frac{S}{2(n - 1)} \, g \Bigr)$$

be the Schouten tensor. For symmetric $2$-tensors $h, k$ let $h \odot k$ be their Kulkarni–Nomizu product, $(h \odot k)(v, w, x, y) = h(v, y) k(w, x) + h(w, x) k(v, y) - h(v, x) k(w, y) - h(w, y) k(v, x)$. The **Weyl tensor** of $g$ is the covariant $4$-tensor $W_g = \operatorname{Rm} - P \odot g$, so that $\operatorname{Rm} = W_g + P \odot g$, and the **$(1, 3)$ Weyl tensor** $C_g$ is defined by $g(C_g(X, Y) Z, V) = W_g(X, Y, Z, V)$; in index notation $C^\rho{}_{\sigma\mu\nu}$. At each point, $W_g$ is the Weyl tensor of the algebraic curvature tensor $\operatorname{Rm}_x$ on the inner product space $(T_x M, g_x)$.

Let $\phi : M \to \mathbb{R}$ be smooth and let $\hat g = e^{2\phi} g$ be the conformal scaling of $g$ by the positive smooth function $e^{2\phi}$; every positive smooth function $u$ is of this form, with $\phi = \frac{1}{2} \log u$. Write $\hat P$, $W_{\hat g}$ and $C_{\hat g}$ for the objects defined from $\hat g$ in the same way. Then:

1. **Schouten tensor.** $\hat P = P - \nabla d\phi + d\phi \otimes d\phi - \frac{1}{2} |d\phi|_g^2 \, g$, where $\nabla d\phi$ is the Hessian of $\phi$ with respect to $g$.
2. **Weyl tensor.** $W_{\hat g} = e^{2\phi} \, W_g$, and therefore $C_{\hat g} = C_g$, that is $C^\rho{}_{\sigma\mu\nu}[e^{2\phi} g] = C^\rho{}_{\sigma\mu\nu}[g]$.

For $n = 3$ the statement is trivial, since then $W_g = 0$ identically.

## Remarks

The same conventions and both conclusions hold verbatim for a smooth pseudo-Riemannian metric $g$ of any signature, in particular for Lorentzian metrics in general relativity, with $|d\phi|_g^2 = g^{-1}(d\phi, d\phi)$, which may then be negative or zero (Wald, *General Relativity*, Appendix D). Stating that version needs the curvature of pseudo-Riemannian metrics, which the Riemannian pages linked here do not cover.

## Depends on

- [Riemann curvature endomorphism](../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Ricci curvature](../curvature-of-riemannian-manifolds/ricci.md)
- [Schouten](../curvature-of-riemannian-manifolds/schouten.md)
- [Kulkarni Nomizu](../curvature-of-riemannian-manifolds/kulkarni-nomizu.md)
- [Weyl](../curvature-of-riemannian-manifolds/weyl.md)
- [Conformal scaling of a Riemannian metric](../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

- [Riemann curvature endomorphism](../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Ricci curvature](../curvature-of-riemannian-manifolds/ricci.md)
- [Schouten](../curvature-of-riemannian-manifolds/schouten.md)
- [Kulkarni Nomizu](../curvature-of-riemannian-manifolds/kulkarni-nomizu.md)
- [Weyl](../curvature-of-riemannian-manifolds/weyl.md)
- [Weyl–Schouten decomposition](../curvature-of-riemannian-manifolds/weyl-add-kulkarni-nomizu-schouten.md)
- [The Weyl tensor vanishes in dimension three](../curvature-of-riemannian-manifolds/weyl-eq-zero-of-finrank-eq-three.md)
- [Conformal scaling of a Riemannian metric](../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §19.7 (the Weyl conformal curvature and its invariance under conformal rescaling of the metric).
- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176, Springer, 2018, Chapter 7 (the Schouten and Weyl tensors and their behaviour under conformal changes of metric).
- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 10, Springer, 1987, Chapter 1 (conformal changes of Riemannian metrics and the Weyl tensor).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Appendix D (conformal transformations, including the invariance of the Weyl tensor with one index raised in any signature).
