# Unbounded polynomial Lyapunov degree for normalized shears

Let

$$
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad L=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$

Let $\alpha^*$ be any real number with $|\alpha^* - 0.7493265463| < 10^{-10}$ for which the pair $\{U, \alpha^* L\}$ does not have the
[finiteness property](finiteness-property-of-a-matrix-family.md); [the critical pair of scaled shears](critical-shear-pair-lacks-the-finiteness-property.md)
gives such a number. Write $r=\rho(U,\alpha^* L)$ for the [joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md). For each positive
integer $d$ there exists $\alpha$ with $0<\alpha<\alpha^*$ such that the pair

$$
\left(\frac{U}{r},\frac{\alpha L}{r}\right)
$$

is absolutely asymptotically stable and has no common polynomial Lyapunov function of degree at most $d$. The denominator uses $\alpha^*$, not the
varying $\alpha$.

## Expansion

A good expansion checks the statement against §3, Corollary 1, equation (10) and footnote 8 of the source below, and then states:

- the stability of the normalized pair for every $\alpha$ with $0<\alpha<\alpha^*$;
- the existence of a nonzero limit, as $\alpha$ tends to $\alpha^*$, of common polynomial Lyapunov functions of bounded degree, and its positive
  definiteness;
- the fact that this limit is an extremal polynomial Lyapunov function of the pair with $\alpha=\alpha^*$.

## Depends on

- [Absolute asymptotic stability under arbitrary switching](absolute-asymptotic-stability-under-switching.md)
- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Complexity of common Lyapunov certificates](common-lyapunov-certificate-complexity.md)
- [Finiteness property of a matrix family](finiteness-property-of-a-matrix-family.md)

## Proof depends on

- [Joint spectral radius criterion for switching stability](joint-spectral-radius-criterion-for-switching-stability.md)
- [The joint spectral radius of a scaled pair of shears is strictly increasing](joint-spectral-radius-of-scaled-shears-is-increasing.md), for the stability of the pairs with $0 < \alpha < \alpha^*$
- [Two planar shears generate infinitely many directions](infinitely-many-directions-for-two-planar-shears.md), for the positive definiteness of a
  limit of Lyapunov functions as $\alpha$ tends to $\alpha^*$
- [An extremal polynomial Lyapunov function gives the finiteness property](extremal-polynomial-lyapunov-function-gives-the-finiteness-property.md), applied to that limit
- [The critical pair of scaled shears does not have the finiteness property](critical-shear-pair-lacks-the-finiteness-property.md), for the existence of an $\alpha^*$ as in the statement

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003); open version [arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1). Locators refer to the open version: §3, Corollary 1, equation (10) and footnote 8, pp. 12–13; the parameter is credited there to
  Hare, Morris, Sidorov and Theys (not read; unverified).
