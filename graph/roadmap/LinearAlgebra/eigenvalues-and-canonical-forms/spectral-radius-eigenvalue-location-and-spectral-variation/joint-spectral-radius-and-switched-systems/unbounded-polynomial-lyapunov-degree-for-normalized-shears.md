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

## Expansion

The proof also uses the finiteness criterion of §3, Theorem 6, and the failure of the finiteness property for the critical pair identified in footnote 8 of Corollary 1.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §3, Corollary 1, equation (10) and footnote 8, pp. 12–13; the parameter is credited there to Hare, Morris, Sidorov and Theys.
