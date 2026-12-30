# Aleksandrov–Fenchel inequality

For any $n$ compact convex sets $K_1, K_2, K_3, \dots, K_n \subset \mathbb{R}^n$ ($n \ge 2$), the mixed volume obeys a reversed Cauchy–Schwarz log-concavity inequality in its first two slots, unifying Brunn–Minkowski and Minkowski's mixed-volume inequalities.

Let $n \ge 2$ and let $K_1, K_2, K_3, \dots, K_n \in \mathcal{K}^n$ be nonempty compact convex sets in $\mathbb{R}^n$. Then

$$V(K_1, K_2, K_3, \dots, K_n)^2 \ge V(K_1, K_1, K_3, \dots, K_n)\, V(K_2, K_2, K_3, \dots, K_n).$$

Repeated application implies that for any fixed reference bodies $K_{m+1}, \dots, K_n \in \mathcal{K}^n$ ($1 \le m \le n$), the function $K \mapsto V(K[m], K_{m+1}, \dots, K_n)^{1/m}$ is concave with respect to Minkowski addition, recovering the Brunn–Minkowski inequality ($m = n$), Minkowski's first and second inequalities, and the Hodge–index-type log-concavity of quermassintegrals $W_j(K)^2 \ge W_{j-1}(K) W_{j+1}(K)$.

## Depends on

- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md)
- [Minkowski's first and second inequalities for mixed volumes](minkowski-first-and-second-inequalities.md)

## Proof depends on

- [Blaschke selection theorem](blaschke-selection-theorem.md)
- [Minkowski's first and second inequalities for mixed volumes](minkowski-first-and-second-inequalities.md)
- [Evaluating a bilinear form by matrix multiplication](../../../../../LinearAlgebra/matrix-algebra/matrices-of-bilinear-and-sesquilinear-forms/evaluating-a-bilinear-form-by-matrix-multiplication.md)
- [Symmetry of a bilinear form in coordinates](../../../../../LinearAlgebra/matrix-algebra/matrices-of-bilinear-and-sesquilinear-forms/symmetry-of-a-bilinear-form-in-coordinates.md)

## Expansion

A complete expansion of Aleksandrov's elementary polytope proof (Schneider, §7.3) should establish:

1. Approximation of general convex bodies by strongly isomorphic simple polytopes via Blaschke selection and continuity of mixed volumes.
2. Representing $V(P_1, P_2, P_3, \dots, P_n)$ on support-height vectors $h_1, h_2 \in \mathbb{R}^N$ of strongly isomorphic simple polytopes as a symmetric bilinear form $\langle h_1, A h_2 \rangle$ with $A$ having nonnegative off-diagonal entries.
3. Induction on dimension $n \ge 2$ using the Frobenius–Perron eigenvalue structure and a continuous path of strongly isomorphic polytopes to prove that the symmetric matrix $A$ has at most one positive eigenvalue (Lorentzian signature), yielding the Lorentzian reversed Cauchy–Schwarz inequality for the bilinear form of $A$.

## Sources

- A. D. Aleksandrov, *Zur Theorie der gemischten Volumina von konvexen Körpern. II & IV*, Mat. Sb. 2 (1937), 1205–1238, and Mat. Sb. 3 (1938), 227–251.
- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 7, §7.3, Theorem 7.3.1, pp. 394–405.
