# Unbounded polynomial Lyapunov degree for normalized shears

Let

$$
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad L=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

There is a fixed $\alpha^*>0$ (the parameter in Corollary 1 of the source, approximately $0.7493265463$). Write $r=\rho(U,\alpha^* L)$. For each positive integer $d$ there exists $\alpha$ with $0<\alpha<\alpha^*$ such that the pair

$$
\left(\frac{U}{r},\frac{\alpha L}{r}\right)
$$

is absolutely asymptotically stable and has no common polynomial Lyapunov function of degree at most $d$. The denominator uses $\alpha^*$, not the varying $\alpha$.

## Depends on

- [Absolute asymptotic stability under arbitrary switching](absolute-asymptotic-stability-under-switching.md)
- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Complexity of common Lyapunov certificates](common-lyapunov-certificate-complexity.md)

## Proof depends on


- [Two planar shears generate infinitely many directions](infinitely-many-directions-for-two-planar-shears.md)
- [Finiteness property of the joint spectral radius](joint-spectral-radius-finiteness-property.md)
- [Piecewise algebraic Lyapunov function](piecewise-algebraic-lyapunov-function.md)
- [A switching trajectory that stays at Lyapunov level one](unit-level-switching-trajectory.md)
- [A compact invariant set forces a product to attain the unit joint spectral radius](compact-invariant-set-optimal-product.md)

## Expansion

The existence conclusion of §3, Theorem 6, still requires the bridge from a unit-level trajectory to a compact invariant set disjoint from the origin. This means extracting a tail with arbitrarily long prefixes that recur later, proving that the nested sets cut out by the associated polynomial along that tail stabilize, and using the recurrence and stabilization to find a nonempty product that maps one such set into itself. The proof cites Lagarias–Wang, Lemmas 3.2 and 3.3, for the first two steps. The theorem's separate bound on the length of an attaining product in terms of the dimension, family size, and degree of the associated polynomial is not needed for Corollary 1.

The other required ingredient is that the critical normalized pair $(U/r,\alpha^*L/r)$ fails the finiteness property. Corollary 1, footnote 8, reports this failure and refers to Hare, Morris, Sidorov, and Theys for the exact parameter, but does not prove the failure.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §3, Corollary 1, equation (10) and footnote 8, pp. 12–13; the parameter is credited there to Hare, Morris, Sidorov and Theys.
