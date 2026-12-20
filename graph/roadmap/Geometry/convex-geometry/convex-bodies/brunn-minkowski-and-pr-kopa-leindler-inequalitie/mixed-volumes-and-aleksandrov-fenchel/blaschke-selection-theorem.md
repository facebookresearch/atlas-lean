# Blaschke selection theorem

Every uniformly bounded sequence of nonempty compact convex sets in $\mathbb{R}^n$ has a subsequence converging in the Hausdorff metric to a nonempty compact convex set.

Let $n \ge 1$, and let $\mathcal{K}^n$ be the space of nonempty compact convex subsets of Euclidean space $\mathbb{R}^n$ endowed with the Hausdorff metric

$$d_H(K, L) = \inf\{\varepsilon \ge 0 : K \subseteq L + \varepsilon B_2^n \text{ and } L \subseteq K + \varepsilon B_2^n\},$$

where $B_2^n$ is the closed Euclidean unit ball. Let $(K_j)_{j \ge 1}$ be a sequence in $\mathcal{K}^n$ contained in a fixed bounded ball $\overline{B}(0, R)$ ($R > 0$).

Then there exist a subsequence $(K_{j_m})_{m \ge 1}$ and a nonempty compact convex set $K \in \mathcal{K}^n$ with $K \subseteq \overline{B}(0, R)$ such that $d_H(K_{j_m}, K) \to 0$ as $m \to \infty$. Equivalently, closed bounded subsets of $(\mathcal{K}^n, d_H)$ are compact.

## Depends on

- [Convex set](../../../convex-set.md)
- [Support function](../../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md)

## Proof depends on

- [Convex set](../../../convex-set.md)
- [Support function](../../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 1, §1.8, Theorem 1.8.7, pp. 62–64.
- P. M. Gruber, [*Convex and Discrete Geometry*](https://doi.org/10.1007/978-3-540-71133-9), Springer Grundlehren 336, 2007, Ch. 6, Theorem 6.3.
