# Bulk-boundary zero-energy edge mode of the semi-infinite SSH chain

On a semi-infinite SSH chain ($n \ge 0$) with $t_1, t_2 > 0$, a normalizable mid-gap eigenstate at energy $\varepsilon_0$ exists if and only if $t_1 < t_2$, and it decays exponentially on sublattice $A$ as $(-t_1/t_2)^n$.

**Theorem.** Let $\varepsilon_0 \in \mathbb{R}$, $t_1 > 0$, and $t_2 > 0$. Consider the semi-infinite SSH operator $H_+$ on $\ell^2(\mathbb{N};\mathbb{C}^2)$ ($n = 0, 1, 2, \dots$) with open boundary at cell $n = 0$:

$$
(H_+\psi)_{A,0} = \varepsilon_0\psi_{A,0} - t_1\psi_{B,0}, \qquad (H_+\psi)_{A,n} = \varepsilon_0\psi_{A,n} - t_1\psi_{B,n} - t_2\psi_{B,n-1} \quad (n \ge 1),
$$

$$
(H_+\psi)_{B,n} = \varepsilon_0\psi_{B,n} - t_1\psi_{A,n} - t_2\psi_{A,n+1} \qquad (n \ge 0).
$$

**1. Topological phase ($0 < t_1 < t_2$).** The kernel $\ker(H_+ - \varepsilon_0 I)$ in $\ell^2(\mathbb{N};\mathbb{C}^2)$ is one-dimensional and spanned by the exponentially localized edge state

$$
\psi_{A,n} = \left(-\frac{t_1}{t_2}\right)^n, \qquad \psi_{B,n} = 0 \qquad (n \ge 0),
$$

with squared norm $\|\psi\|_2^2 = \big(1 - (t_1/t_2)^2\big)^{-1}$ and localization length $\xi = a_{\mathrm{cell}} / \ln(t_2/t_1)$.

**2. Trivial phase ($t_1 \ge t_2 > 0$).** The equation $(H_+ - \varepsilon_0 I)\psi = 0$ has no nonzero solution in $\ell^2(\mathbb{N};\mathbb{C}^2)$: $\ker(H_+ - \varepsilon_0 I) = \{0\}$.

In particular, the number of zero-energy boundary states on the left edge equals the bulk chiral winding number $\nu \in \{0, 1\}$.

## Context

Exact prototype of bulk-boundary correspondence in one-dimensional chiral topological insulators. On a finite open chain of $N$ cells with $0 < t_1 < t_2$, the left $A$-edge mode and right $B$-edge mode hybridize with exponentially small splitting $O((t_1/t_2)^N)$.

## Depends on

- [Su–Schrieffer–Heeger dimerized tight-binding chain model](su-schrieffer-heeger-chain-model.md)
- [Chiral winding number and Zak phase of the SSH chain](ssh-chiral-winding-number-and-zak-phase.md)

## Proof depends on

- [Su–Schrieffer–Heeger dimerized tight-binding chain model](su-schrieffer-heeger-chain-model.md)

## Expansion

Setting $(H_+ - \varepsilon_0 I)\psi = 0$ decouples the sublattices. From $A,0$: $-t_1\psi_{B,0} = 0 \implies \psi_{B,0} = 0$ since $t_1 > 0$; induction on $A,n$ ($n \ge 1$) forces $\psi_{B,n} = -(t_2/t_1)\psi_{B,n-1} = 0$ for all $n \ge 0$. From $B,n$: $\psi_{A,n+1} = -(t_1/t_2)\psi_{A,n}$, so $\psi_{A,n} = (-t_1/t_2)^n \psi_{A,0}$. The geometric series $\sum_{n=0}^\infty (t_1/t_2)^{2n}$ converges iff $t_1 < t_2$.

## Sources

- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Section 1.5.2, Eqs. (1.42)–(1.54), [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
- W. P. Su, J. R. Schrieffer and A. J. Heeger, "Soliton excitations in polyacetylene", *Physical Review B* 22, 2099–2111 (1980), [doi.org](https://doi.org/10.1103/PhysRevB.22.2099).
