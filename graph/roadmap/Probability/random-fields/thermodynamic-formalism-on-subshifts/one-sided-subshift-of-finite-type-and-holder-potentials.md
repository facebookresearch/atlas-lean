# One-sided mixing subshifts of finite type and Hölder potentials

A one-sided mixing subshift of finite type $(\Sigma_A^+, \sigma)$ equipped with an ultrametric $d_\theta$ provides the canonical compact symbolic phase space for thermodynamic formalism and the Banach space $\mathcal{F}_\theta(\Sigma_A^+)$ of Hölder-continuous potentials.

Let $\mathcal{A}$ be a finite alphabet of cardinality $|\mathcal{A}| \ge 2$ and let $A = (A_{ab})$ be an essential $0$-$1$ matrix indexed by $\mathcal{A} \times \mathcal{A}$ (every row and column contains at least one $1$). The **one-sided subshift of finite type (SFT)** associated with $A$ is the closed shift-invariant subset

$$
\Sigma_A^+ = \bigl\{x = (x_k)_{k \ge 0} \in \mathcal{A}^{\mathbb{N}} : A_{x_k, x_{k+1}} = 1 \text{ for all } k \ge 0\bigr\},
$$

equipped with the left shift $(\sigma x)_k = x_{k+1}$. The SFT is **topologically mixing** (equivalently, $A$ is **primitive** when $A$ is essential) if there exists an integer $M \ge 1$ such that every entry of $A^M$ is strictly positive.

For any admissible word $(a_0, \dots, a_{n-1})$ ($n \ge 1$), the **$n$-cylinder** $[a_0 \dots a_{n-1}]$ consists of all $x \in \Sigma_A^+$ with $x_k = a_k$ for $0 \le k < n$. Fix $\theta \in (0, 1)$. The metric $d_\theta(x, y) = \theta^{\inf\{k \ge 0 : x_k \neq y_k\}}$ (with $d_\theta(x, x) = 0$) metrizes the product topology on $\Sigma_A^+$. The Banach space $\mathcal{F}_\theta(\Sigma_A^+)$ of **$\theta$-Hölder continuous potentials** consists of all functions $\varphi : \Sigma_A^+ \to \mathbb{R}$ (or $\mathbb{C}$) with finite norm

$$
\|\varphi\|_\theta = \|\varphi\|_\infty + |\varphi|_\theta, \qquad |\varphi|_\theta = \sup_{x \neq y} \frac{|\varphi(x) - \varphi(y)|}{d_\theta(x, y)} = \sup_{n \ge 0} \frac{\operatorname{var}_n(\varphi)}{\theta^n},
$$

where the $n$-th variation of $\varphi$ is

$$
\operatorname{var}_n(\varphi) = \sup\bigl\{|\varphi(x) - \varphi(y)| : x_k = y_k \text{ for } 0 \le k < n\bigr\}.
$$

## Depends on

- [Full shift space](../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md)
- [The one-sided left shift](../../../Dynamics/ergodic-theory/mixing/shift.md)

## Proof depends on

- [Full shift space](../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md)
- [The one-sided left shift](../../../Dynamics/ergodic-theory/mixing/shift.md)

## Sources

- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Lecture Notes in Mathematics 470, Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
- W. Parry and M. Pollicott, *Zeta Functions and the Periodic Orbit Structure of Hyperbolic Dynamics*, Astérisque 187–188, Société Mathématique de France (1990), Chapter 1, [NUMDAM](https://www.numdam.org/item/AST_1990__187-188__1_0/).
