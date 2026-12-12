# KdV Lax pair and Magri bi-Hamiltonian hierarchy

The Korteweg–de Vries equation $u_t - 6 u u_x + u_{xxx} = 0$ is equivalent to the Lax equation $L_t = [B, L]$ for the one-dimensional Schrödinger operator $L = -\partial_x^2 + u$ and admits a compatible bi-Hamiltonian structure.

Consider a real-valued smooth function $u(x, t)$ on $\mathbb{R} \times I$ (for instance, Schwartz class in $x$ for each $t \in I$, so boundary terms at $\pm\infty$ vanish). The **Korteweg–de Vries (KdV) equation** is

$$
u_t - 6 u u_x + u_{xxx} = 0.
$$

Define the formal differential operators on $C^\infty(\mathbb{R})$ (parametrized by $t \in I$):

$$
L(t) = -\partial_x^2 + u(x, t), \qquad B(t) = -4\partial_x^3 + 3\!\left(u\,\partial_x + \partial_x u\right) = -4\partial_x^3 + 6 u\,\partial_x + 3 u_x.
$$

**Theorem (Lax 1968; Gardner 1971; Magri 1978).**

1. **Exact Lax commutator identity:** On $C^\infty(\mathbb{R})$, all derivative terms of order $\ge 1$ cancel identically in the commutator $[B, L]$, leaving the pure multiplication operator

$$
[B(t), L(t)] = 6 u u_x - u_{xxx}.
$$

Consequently, the operator equation $L_t = [B, L]$ holds if and only if $u$ satisfies the KdV equation $u_t - 6 u u_x + u_{xxx} = 0$. Moreover, $L(t)$ is formally self-adjoint and $B(t)$ is formally skew-adjoint ($B^* = -B$).
2. **Bi-Hamiltonian structure:** Define the two compatible skew-adjoint Poisson operators $J_1 = \partial_x$ (Gardner–Faddeev–Zakharov bracket) and $J_2 = -\partial_x^3 + 4u\partial_x + 2u_x$ (the Magri bracket $-\partial_x^3 + 2u\partial_x + 2\partial_x u$), together with the functionals $H_1[u] = \frac{1}{2} \int_{\mathbb{R}} u^2\,dx$ and $H_2[u] = \int_{\mathbb{R}} (\frac{1}{2} u_x^2 + u^3)\,dx$. Then KdV is simultaneously Hamiltonian with respect to both brackets:

$$
u_t = J_1 \frac{\delta H_2}{\delta u} = J_2 \frac{\delta H_1}{\delta u} = 6 u u_x - u_{xxx}.
$$

Iterating the Lenard–Magri recursion $J_1 \frac{\delta H_{n+1}}{\delta u} = J_2 \frac{\delta H_n}{\delta u}$ produces an infinite sequence of local polynomial conservation laws $\{H_n\}_{n \ge 0}$ in mutual involution under both Poisson brackets.

## Depends on

- [Lax pairs and isospectral evolution](lax-pair-and-isospectral-flow.md)
- [Poisson bracket](../../../Algebra/nonassociative-algebras/poisson-algebras-and-poisson-ideals/poisson-bracket.md)

## Proof depends on

- [Lax pairs and isospectral evolution](lax-pair-and-isospectral-flow.md)

## Sources

- P. D. Lax, "Integrals of nonlinear equations of evolution and solitary waves", *Communications on Pure and Applied Mathematics* 21 (1968), 467–490. https://doi.org/10.1002/cpa.3160210503, §2 (Lax pair for KdV, here rescaled from Lax's $u_t + u u_x + u_{xxx} = 0$ normalization to $u_t - 6 u u_x + u_{xxx} = 0$).
- F. Magri, "A simple model of the integrable Hamiltonian equation", *Journal of Mathematical Physics* 19 (1978), 1156–1162. https://doi.org/10.1063/1.523777, §3 (bi-Hamiltonian formulation and Lenard–Magri recursion for KdV).
- L. D. Faddeev and L. A. Takhtajan, *Hamiltonian Methods in the Theory of Solitons*, Classics in Mathematics, Springer, 1987. https://doi.org/10.1007/978-3-540-69969-9, Part Two, Chapter I, §5 (Gardner and Magri Poisson brackets for KdV).
