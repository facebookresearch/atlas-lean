# Identification of the Lie algebra of Spin(p, q) with Clifford bivectors

The Lie algebra $\mathfrak{spin}(p, q)$ is canonically isomorphic to the space of grade-$2$ bivectors $C\ell^{(2)}(p, q)$ equipped with the Clifford commutator bracket, and the differential of $\widetilde{\operatorname{Ad}}$ sends $\frac{1}{2} e_i e_j$ to the infinitesimal generator of rotation or boost in the $(e_i, e_j)$-plane.

Let $p, q \ge 0$ with $n = p + q \ge 2$, and let $\{e_1, \dots, e_n\}$ be an orthonormal basis of $\mathbb{R}^{p, q}$ with $e_i^2 = \varepsilon_i \in \{+1, -1\}$ ($Q_{p,q}(e_i) = \varepsilon_i$).

1. **Bivector Lie algebra:** The tangent space at $1 \in \mathrm{Spin}^+(p, q) \subset C\ell^+(p, q)$ is precisely the $\binom{n}{2}$-dimensional subspace of bivectors

$$
\mathfrak{spin}(p, q) = C\ell^{(2)}(p, q) = \operatorname{span}_{\mathbb{R}}\{e_i e_j : 1 \le i < j \le n\},
$$

closed under the commutator bracket $[A, B] = A B - B A$.

2. **Lie algebra isomorphism with $\mathfrak{so}(p, q)$:** The differential $d(\widetilde{\operatorname{Ad}})_1 : \mathfrak{spin}(p, q) \xrightarrow{\sim} \mathfrak{so}(p, q)$ acts on $v \in \mathbb{R}^{p, q}$ by the commutator $d(\widetilde{\operatorname{Ad}})_1(B)(v) = [B, v] = B v - v B$. In particular, for $i \ne j$,

$$
d(\widetilde{\operatorname{Ad}})_1\!\left(\frac{1}{2} e_i e_j\right)(e_k) = \varepsilon_j \delta_{jk} e_i - \varepsilon_i \delta_{ik} e_j,
$$

which equals the elementary skew-adjoint generator $E_{ij} \in \mathfrak{so}(p, q)$ defined by $E_{ij}(e_i) = -\varepsilon_i e_j$, $E_{ij}(e_j) = \varepsilon_j e_i$, and $E_{ij}(e_k) = 0$ for $k \notin \{i, j\}$ (infinitesimal rotation when $\varepsilon_i \varepsilon_j = +1$, since $(e_i e_j)^2 = -1$, and infinitesimal hyperbolic boost when $\varepsilon_i \varepsilon_j = -1$, since $(e_i e_j)^2 = +1$).

## Proof route

Identify $T_1\mathrm{Spin}^+(p, q)$ inside the finite-dimensional associative algebra $C\ell^+(p, q)$ by differentiating smooth curves $t \mapsto \exp(t B)$ ($B \in C\ell^{(2)}(p, q)$) at $t = 0$ and verifying that the induced Lie bracket on tangent vectors at the identity matches the associative commutator $[A, B] = AB - BA$, while differentiating $\widetilde{\operatorname{Ad}}_{\exp(tB)}(v) = \exp(tB)v\exp(-tB)$ at $t = 0$ gives $[B, v]$.

## Depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md)
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md)
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [The differential of multiplication at the identity](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-groups-as-smooth-manifolds/mfderiv-mul-one-one-apply.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 11, §11.3 (p. 401).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230).
