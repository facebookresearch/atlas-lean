# Derrick's scaling theorem on static scalar solitons

For a static scalar field on $\mathbb{R}^d$ with energy $T + U$, where $T$ is the gradient energy and $U = \int V(\phi)$ with $V \ge 0$, stationarity under the dilations $\phi(x) \mapsto \phi(\lambda x)$ forces $(d-2) T + d U = 0$. So for $d \ge 3$ every such finite-energy configuration is constant, and for $d = 2$ it lies in the zero set of $V$.

**Setting.** Let $d, N \ge 1$ and let $V : \mathbb{R}^N \to [0, \infty)$ be continuous with $V(0) = 0$. For $\phi \in C^1(\mathbb{R}^d; \mathbb{R}^N)$ set

$$
T[\phi] = \frac12 \int_{\mathbb{R}^d} |\nabla \phi(x)|^2\, dx, \qquad U[\phi] = \int_{\mathbb{R}^d} V(\phi(x))\, dx, \qquad E[\phi] = T[\phi] + U[\phi] \in [0, \infty],
$$

where $|\nabla\phi|^2 = \sum_{i=1}^d \sum_{A=1}^N (\partial_i \phi^A)^2$. Call $\phi$ of **finite energy** if $E[\phi] < \infty$. For $\lambda > 0$ let $\phi_\lambda(x) = \phi(\lambda x)$; the change of variables $y = \lambda x$ gives

$$
T[\phi_\lambda] = \lambda^{2-d}\, T[\phi], \qquad U[\phi_\lambda] = \lambda^{-d}\, U[\phi],
$$

so $\lambda \mapsto E[\phi_\lambda]$ is differentiable on $(0, \infty)$ for finite-energy $\phi$. Call such $\phi$ **stationary under dilations** if $\frac{d}{d\lambda} E[\phi_\lambda] \big|_{\lambda = 1} = 0$.

**Theorem (Derrick 1964).** Let $\phi \in C^1(\mathbb{R}^d; \mathbb{R}^N)$ be of finite energy and stationary under dilations. Then

$$
(d - 2)\, T[\phi] + d\, U[\phi] = 0 .
$$

Consequently:

1. If $d \ge 3$, then $T[\phi] = U[\phi] = 0$, so $\phi$ is constant, equal to a zero of $V$.
2. If $d = 2$, then $U[\phi] = 0$, so $V(\phi(x)) = 0$ for every $x \in \mathbb{R}^2$: $\phi$ takes values in the zero set of $V$ (and is constant when $V$ vanishes only at $0$).
3. If $d = 1$, then $T[\phi] = U[\phi]$ (equipartition).

The hypothesis holds in particular for every finite-energy $\phi$ that minimizes $E$ among finite-energy $C^1$ fields, since each $\phi_\lambda$ is a competitor. Hence for $d \ge 3$ the only minimizers are constant fields.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. H. Derrick, "Comments on nonlinear wave equations as models for elementary particles", *Journal of Mathematical Physics* 5 (1964), 1252–1254. https://doi.org/10.1063/1.1704233
- N. Manton and P. Sutcliffe, *Topological Solitons*, Cambridge University Press, 2004. https://doi.org/10.1017/CBO9780511617034, chapter "Solitons — general theory" (Derrick's theorem and scaling arguments).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 28 (solitons and topological defects in field theory).
