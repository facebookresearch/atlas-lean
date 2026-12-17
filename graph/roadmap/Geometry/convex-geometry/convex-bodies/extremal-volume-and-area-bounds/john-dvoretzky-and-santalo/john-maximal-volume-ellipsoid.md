# Existence and uniqueness of John's maximal-volume inscribed ellipsoid

Every compact convex body $K \subset \mathbb{R}^n$ with nonempty interior contains a unique ellipsoid of maximal Euclidean volume, called the John ellipsoid of $K$, centered at the origin whenever $K$ is origin-symmetric.

Let $n \ge 1$ and let $K \subset \mathbb{R}^n$ be a compact convex set with nonempty interior ($\operatorname{vol}_n(K) > 0$). An **ellipsoid** in $\mathbb{R}^n$ is an image $E = T(B_2^n) + c$ of the closed Euclidean unit ball under a positive-definite symmetric linear operator $T \succ 0$ and a translation $c \in \mathbb{R}^n$, with volume $\operatorname{vol}_n(E) = \omega_n \det(T)$.

Then:

1. (**Existence.**) There exists an ellipsoid $E \subseteq K$ maximizing $\operatorname{vol}_n(E)$ among all ellipsoids contained in $K$.
2. (**Uniqueness.**) The maximal-volume inscribed ellipsoid $E$ is unique: if $T_1(B_2^n) + c_1 \subseteq K$ and $T_2(B_2^n) + c_2 \subseteq K$ both attain the maximum volume, then $T_1 = T_2$ and $c_1 = c_2$ (by strict log-concavity of $\det$ on the cone of positive-definite symmetric matrices).
3. (**Symmetry preservation.**) If $K$ is origin-symmetric ($-K = K$), then its unique John ellipsoid $E$ is also centered at the origin ($c = 0$).

## Depends on

- [Convex set](../../../convex-set.md)
- [Ellipsoid](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/ellipsoid-method/ellipsoid.md)

## Proof depends on

- [Convex set](../../../convex-set.md)
- [Ellipsoid](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/ellipsoid-method/ellipsoid.md)

## Sources

- F. John, *Extremum problems with inequalities as subsidiary conditions*, in *Studies and Essays Presented to R. Courant*, Interscience, 1948, 187–204 (reprinted in [*Traces and Emergence of Nonlinear Programming*](https://doi.org/10.1007/978-3-0348-0439-4_9), Birkhäuser, 2014).
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 2, §2.1, Theorem 2.1.1, pp. 49–51.
