# Evaluation algebraic geometry code (Goppa code)

Given $n$ distinct $\mathbb{F}_q$-rational places $P_1, \dots, P_n$ of an algebraic function field $F/\mathbb{F}_q$ and a divisor $G$ with $\operatorname{supp}(G) \cap \{P_1, \dots, P_n\} = \emptyset$, the evaluation algebraic geometry code $C_{\mathcal{L}}(D, G)$ is the image of the Riemann–Roch space $\mathcal{L}(G)$ under evaluation at $P_1, \dots, P_n$.

Let $F/\mathbb{F}_q$ be an algebraic function field of genus $g \ge 0$ with full constant field $\mathbb{F}_q$. Let $P_1, \dots, P_n$ ($n \ge 1$) be pairwise distinct rational places (places of degree $1$) of $F$, let $D = P_1 + \dots + P_n$, and let $G$ be a divisor of $F$ whose support is disjoint from $\operatorname{supp}(D) = \{P_1, \dots, P_n\}$.

For every $f \in \mathcal{L}(G)$, each $P_i$ is outside the pole divisor of $f$, so the residue class $f(P_i) \in \mathbb{F}_q$ is well-defined. The **evaluation algebraic geometry code** (or **functional Goppa code**) associated to $(D, G)$ is the $\mathbb{F}_q$-linear code of length $n$ defined by

$$
C_{\mathcal{L}}(D, G) = \left\{\bigl(f(P_1), f(P_2), \dots, f(P_n)\bigr) \in \mathbb{F}_q^n : f \in \mathcal{L}(G)\right\}.
$$

When $F = \mathbb{F}_q(x)$ (genus $g = 0$), $G = (k - 1)P_\infty$, and $P_1, \dots, P_n$ are finite rational places, $C_{\mathcal{L}}(D, G)$ recovers the classical Reed–Solomon code of length $n$ and dimension $k$.

## Depends on

- [Genus of a smooth proper curve](../../../../AlgebraicGeometry/algebraic-curves/jacobians-of-curves/genus.md)

## Proof depends on

None.

## Sources

- V. D. Goppa, "Codes on algebraic curves", *Soviet Mathematics – Doklady* **24** (1981), 170–172.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Definition 2.2.1.
