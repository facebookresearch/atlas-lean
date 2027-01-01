# Greenberg–Stevens theorem on Mazur–Tate–Teitelbaum exceptional zeros

For every elliptic curve $E/\mathbb{Q}$ with split multiplicative reduction at a prime $p \ge 5$, Greenberg and Stevens proved the Mazur–Tate–Teitelbaum exceptional zero formula $L_p'(E, 1, 1) = \mathcal{L}_p(E) \cdot L(E, 1) / \Omega_E^+$.

Let $p \ge 5$ be a prime, let $E$ be an elliptic curve over $\mathbb{Q}$ with split multiplicative reduction at $p$, and let $q_E \in p\mathbb{Z}_p \setminus \{0\}$ be the Tate period of the $p$-adic uniformization of $E(\bar{\mathbb{Q}}_p)$ by $\bar{\mathbb{Q}}_p^\times / q_E^{\mathbb{Z}}$. Then the Mazur–Tate–Teitelbaum exceptional zero conjecture holds unconditionally:

$$
L_p'(E, 1, 1) = \mathcal{L}_p(E) \cdot \frac{L(E, 1)}{\Omega_E^+}, \qquad \mathcal{L}_p(E) = \frac{\log_p(q_E)}{\operatorname{ord}_p(q_E)},
$$

where $\log_p$ is the Iwasawa $p$-adic logarithm normalized by $\log_p(p) = 0$.

## Expansion

Decompose the proof following Greenberg–Stevens (1993, *Invent. Math.* 111, 407–447):

- Hida's $p$-adic family $f_\kappa$ of ordinary eigenforms passing through the weight-$2$ newform $f_E$ at $\kappa = 2$, with analytic $U_p$-eigenvalue $a_p(\kappa)$ satisfying $a_p(2) = 1$ (Greenberg–Stevens §2, Theorem 2.6);
- construction of the two-variable $p$-adic $L$-function and functional equation for the improved two-variable $p$-adic $L$-function (Theorem 5.15), yielding $L_p'(E, 1, 1) = -2 a_p'(2) \cdot L(E, 1) / \Omega_E^+$ (Theorem 7.1);
- deformation-theoretic computation of the $p$-adic Galois representation attached to the Hida family restricted to $G_{\mathbb{Q}_p}$, proving the $\mathcal{L}$-invariant identity $\mathcal{L}_p(E) = -2 a_p'(2)$ (Theorem 3.18);
- combination of Theorems 3.18 and 5.15 to establish Theorem 0.3 and the general character-twist form Theorem 7.1 for all primes $p \ge 5$.

## Depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for the $p$-adic $L$-function $L_p(E, 1, s)$
- [p-adic Birch and Swinnerton-Dyer and Mazur–Tate–Teitelbaum exceptional zero conjectures](p-adic-bsd-and-exceptional-zero-conjecture.md), for the Mazur–Tate–Teitelbaum exceptional zero formula
- [The Tate curve over Laurent series](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/tate-curve/tate-laurent.md), for the Tate period $q_E$

## Proof depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for the modular-symbol $p$-adic $L$-function
- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), identifying $E$ with the weight-$2$ newform $f_E$ embedded in a Hida family
- [The Tate curve over Laurent series](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/tate-curve/tate-laurent.md), relating the local Galois representation at $p$ to $q_E$

## Sources

- Ralph Greenberg and Glenn Stevens, [*$p$-adic $L$-functions and $p$-adic periods of modular forms*](https://doi.org/10.1007/BF01231294), Invent. Math. 111 (1993), 407–447, Theorem 0.3 (p. 409), Theorem 3.18, Theorem 5.15, and Theorem 7.1.
