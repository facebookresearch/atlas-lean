# Complexity of common Lyapunov certificates

Fix a finite nonempty family $\Sigma$ of real $n\times n$ matrices ($n\ge1$). In each class below a candidate $V:\mathbb R^n\to\mathbb R$ must vanish at $0$, be strictly positive away from $0$, and satisfy

$$
V(Ax)<V(x)\qquad(A\in\Sigma,\ x\ne0).
$$

The **complexity** parameter is specific to the chosen class:

- **Polynomial:** $V$ is a homogeneous polynomial of positive even degree. Its complexity is its degree.
- **Polytopic:** $V(x)=\max_{1\le j\le s}|c_j^{\mathsf T}x|$, with $c_1,\ldots,c_s$ spanning $\mathbb R^n$. Its complexity is the number of facets of the polytope $\{x : V(x)\le1\}$, not the number $s$ of absolute linear forms.
- **Maximum of quadratics:** $V(x)=\max_{1\le j\le s}x^{\mathsf T}P_jx$, where every $P_j$ is real symmetric positive definite. The count is $s$ pieces.
- **Minimum of quadratics:** the same definition with a pointwise minimum in place of the maximum, counting $s$ pieces.

A certificate has complexity at most $d$ if it lies in the chosen class with degree, number of facets or number of pieces at most $d$. The decrease must hold for every matrix, not just for one switching signal.

## Depends on

None.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §1, pp. 2–4, definitions of polynomial, polytopic, max-of-quadratics and min-of-quadratics Lyapunov functions; the facet count for the polytopic class is the one used in §1, Theorem 1, p. 5, §2, Theorem 4, p. 9, and §4, Theorem 7, p. 14.
