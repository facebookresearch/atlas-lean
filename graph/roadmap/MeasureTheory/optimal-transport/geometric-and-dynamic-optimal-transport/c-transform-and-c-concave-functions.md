# $c$-transform and $c$-concave potentials

For a real-valued ground cost $c : X \times Y \to \mathbb{R}$, the $c$-transform maps a potential $\psi : Y \to [-\infty, \infty)$ to the largest potential $\psi^c(x) = \inf_{y \in Y} (c(x, y) - \psi(y))$ satisfying the Kantorovich dual constraint, generalizing the Legendre–Fenchel conjugate.

Let $X$ and $Y$ be nonempty sets and let $c : X \times Y \to \mathbb{R}$ be a real-valued cost function.

1. For any function $\psi : Y \to \mathbb{R} \cup \{-\infty\}$ not identically $-\infty$, its **$c$-transform** $\psi^c : X \to \mathbb{R} \cup \{-\infty\}$ is defined by

$$
\psi^c(x) := \inf_{y \in Y} \bigl(c(x, y) - \psi(y)\bigr) \qquad (x \in X).
$$

Symmetrically, for $\varphi : X \to \mathbb{R} \cup \{-\infty\}$ not identically $-\infty$, its **$c$-transform** (or $\bar{c}$-transform) $\varphi^{\bar{c}} : Y \to \mathbb{R} \cup \{-\infty\}$ is $\varphi^{\bar{c}}(y) := \inf_{x \in X} (c(x, y) - \varphi(x))$.
2. A function $\varphi : X \to \mathbb{R} \cup \{-\infty\}$ is **$c$-concave** if it is not identically $-\infty$ and $\varphi = \psi^c$ for some $\psi : Y \to \mathbb{R} \cup \{-\infty\}$ (equivalently, $\varphi = (\varphi^{\bar{c}})^c$).
3. The **$c$-superdifferential** of a $c$-concave function $\varphi$ is the set

$$
\partial^c \varphi := \bigl\{ (x, y) \in X \times Y : \varphi(x) + \varphi^{\bar{c}}(y) = c(x, y) \bigr\}.
$$

When $X = Y = \mathbb{R}^d$ and $c(x, y) = \frac{1}{2}|x - y|^2$, a function $\varphi$ is $c$-concave if and only if $u(x) := \frac{1}{2}|x|^2 - \varphi(x)$ is proper, convex, and lower semicontinuous, and $(x, y) \in \partial^c \varphi$ iff $y \in \partial u(x)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Grundlehren 338, Springer, 2009: Chapter 5, Definition 5.2 and Proposition 5.8.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Progress in Nonlinear Differential Equations and Their Applications 87, Birkhäuser, 2015: Section 1.6.1.
