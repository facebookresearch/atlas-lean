# Minimum number of invariants separating finite-field orbits

Let $F=\mathbb F_q$, let $V=F^n$, and let $G\le\mathrm{GL}(V)$. The action on $F[V]=F[x_1,\ldots,x_n]$ is given by $(g\cdot f)(v)=f(g^{-1}v)$. A subset of $F[V]^G$ is separating if it distinguishes every pair of points of $V$ that can be distinguished by an invariant. Equivalently, its values distinguish the $G$-orbits on $V$; only $F$-rational points are tested.

Write $W_1,\ldots,W_k$ for these orbits and put $\gamma=\lceil\log_q k\rceil$. The minimum cardinality of a separating set is $\gamma$.

The following construction attains that minimum. For $w=(w_1,\ldots,w_n)\in V$, and then for each orbit $W_j$, put

$$
f_w(x)=(-1)^n\prod_{i=1}^n\ \prod_{a\in F\setminus\{w_i\}}(x_i-a),\qquad
f_j=\sum_{w\in W_j}f_w,\qquad N_j=\prod_{g\in G}(g\cdot f_j).
$$

The polynomial $f_j$ evaluates to the indicator of $W_j$ on $V$ but need not belong to the invariant ring; $N_j$ is an invariant polynomial with the same values as $f_j$ at all points of $V$. Take any matrix $(a_{ij})\in F^{\gamma\times k}$ with pairwise distinct columns. Its row combinations

$$
t_i=\sum_{j=1}^k a_{ij}N_j\qquad(1\le i\le\gamma)
$$

form a separating set of minimum cardinality, with each polynomial of total degree at most $|G|n(q-1)$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) for the polynomial ring $F[V]$ and total degree.
- [The fixed subring of a group action](../fixed-subring.md) for the polynomial invariants under the induced action, and [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) for the rational points compared in the separation condition (v1, pp. 1–2).
- [The orbits of a group action partition the set acted on](../../../../GroupTheory/permutation-groups/group-actions/orbits-partition.md) and [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md) for the indexing and evaluation conventions of (1.1)–(1.3) (v1, p. 3).

## Proof depends on

- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md) with no prescribed positions counts the $q^r$ possible lists of values of $r$ invariants, giving the lower bound from the $k$ distinct orbits and the existence of $k$ distinct columns when $r=\gamma$.
- The point polynomials on v1 p. 3 vanish off their specified points and are normalized by the product of the nonzero field elements, so the orbit sums in (1.1) evaluate as in (1.2).
- [The product of all translates lies in the fixed subring](../invariance-of-the-group-norm.md) places each $N_j$ in the invariant ring, and the orbit-indicator evaluations are unchanged by the product of translates in (1.3).
- The evaluation formula in the proof of Theorem 1.1 (v1, pp. 3–4) gives column $j$ of the chosen matrix as the list of values at any representative of $W_j$.
- Each point polynomial has $n(q-1)$ linear factors, and linear substitutions do not increase total degree, giving the stated bound for the products and their linear combinations in Theorem 1.1(2).

## Expansion

Formalize the cardinality lower bound and the invariant row combinations that attain it with the degree bound of Theorem 1.1.

## Sources

- Gregor Kemper, Artem Lopatin and Fabian Reimers, [*Separating invariants over finite fields*](https://doi.org/10.1016/j.jpaa.2021.106904), *Journal of Pure and Applied Algebra* **226** (2022), no. 4, article 106904. Locators for [arXiv:2011.07408v1](https://arxiv.org/abs/2011.07408v1): rational-point separation and orbit conventions, pp. 1–2; (1.1)–(1.4) and Theorem 1.1(1)–(2), p. 3; proof, pp. 3–4.
