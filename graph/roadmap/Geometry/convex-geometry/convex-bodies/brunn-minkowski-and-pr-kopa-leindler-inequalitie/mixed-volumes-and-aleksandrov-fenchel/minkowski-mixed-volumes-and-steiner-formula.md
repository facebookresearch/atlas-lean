# Minkowski mixed volumes and Steiner's formula

The $n$-dimensional volume of a nonnegative Minkowski linear combination $\lambda_1 K_1 + \cdots + \lambda_m K_m$ of compact convex sets in $\mathbb{R}^n$ is a homogeneous polynomial of degree $n$ in $\lambda_1, \dots, \lambda_m$ whose symmetric coefficients define the mixed volumes $V(K_{i_1}, \dots, K_{i_n}) \ge 0$ and Steiner's formula for parallel bodies.

Let $n \ge 1$ and let $\mathcal{K}^n$ be the space of nonempty compact convex sets in $\mathbb{R}^n$.

**Minkowski's theorem on mixed volumes.** There exists a unique symmetric, nonnegative, translation-invariant, Minkowski-multilinear functional $V : (\mathcal{K}^n)^n \to [0, \infty)$ (the **mixed volume**) such that for every integer $m \ge 1$, every $K_1, \dots, K_m \in \mathcal{K}^n$, and all $\lambda_1, \dots, \lambda_m \ge 0$,

$$\operatorname{vol}_n(\lambda_1 K_1 + \cdots + \lambda_m K_m) = \sum_{i_1, \dots, i_n = 1}^m \lambda_{i_1} \cdots \lambda_{i_n}\, V(K_{i_1}, \dots, K_{i_n}),$$

with $V(K, \dots, K) = \operatorname{vol}_n(K)$.

**Steiner's formula and intrinsic volumes.** Taking $m = 2$, $K_1 = K$, and $K_2 = B_2^n$ (the closed unit ball) yields **Steiner's formula** for all $r \ge 0$:

$$\operatorname{vol}_n(K + r B_2^n) = \sum_{j=0}^n \binom{n}{j} W_j(K)\, r^j = \sum_{k=0}^n \omega_{n-k} V_k(K)\, r^{n-k},$$

where $W_j(K) = V(K[n-j], B_2^n[j])$ are the quermassintegrals and $V_k(K) = \binom{n}{k} W_{n-k}(K) / \omega_{n-k}$ are the intrinsic volumes (invariant under isometric embedding into higher dimensions).

## Depends on

- [Convex set](../../../convex-set.md)
- [Steiner polynomial of a set](../root-bounds-for-steiner-polynomials/is-steiner-polynomial.md)

## Proof depends on

- [Blaschke selection theorem](blaschke-selection-theorem.md)
- [Steiner polynomial of a set](../root-bounds-for-steiner-polynomials/is-steiner-polynomial.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 5, §5.1, Theorem 5.1.7 and Eq. (4.1), pp. 275–281.
- P. M. Gruber, [*Convex and Discrete Geometry*](https://doi.org/10.1007/978-3-540-71133-9), Springer Grundlehren 336, 2007, Ch. 6.
