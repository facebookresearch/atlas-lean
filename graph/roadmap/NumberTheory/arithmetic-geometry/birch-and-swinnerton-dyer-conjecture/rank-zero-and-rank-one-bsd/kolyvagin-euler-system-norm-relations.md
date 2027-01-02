# Kolyvagin's Euler system of Heegner points and norm relations

Under the Heegner hypothesis, the ring-class Heegner points $y_n \in E(H_n)$ indexed by squarefree products $n$ of inert primes satisfy the Kolyvagin Euler-system norm relation $\operatorname{Tr}_{H_{n\ell}/H_n}(y_{n\ell}) = a_\ell y_n$ and the Frobenius congruence relation modulo primes above $\ell$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$ with modular parametrization $\varphi \colon X_0(N) \to E$ sending $\infty$ to $O$. Let $K$ be an imaginary quadratic field of discriminant $D_K \ne -3, -4$ in which every prime dividing $N$ splits. Let $\mathcal{N}$ be the set of squarefree positive integers $n$ whose prime factors $\ell$ are all inert in $K$ and do not divide $N D_K$. For each $n \in \mathcal{N}$, let $H_n$ be the ring class field of $K$ of conductor $n$ and let $y_n = \varphi(x_n) \in E(H_n)$ be the corresponding Heegner point, choosing the points compatibly under the conductor-changing isogenies. Then for every $n \in \mathcal{N}$ and every prime $\ell$ inert in $K$ with $\ell \nmid n N D_K$:

1. **Distribution (norm) relation:**

$$
\operatorname{Tr}_{H_{n\ell}/H_n}(y_{n\ell}) = a_\ell(E) \, y_n \qquad \text{in } E(H_n),
$$

where $a_\ell(E) = \ell + 1 - |\tilde{E}(\mathbb{F}_\ell)|$;

2. **Congruence relation:** for every prime ideal $\lambda'$ of $H_{n\ell}$ above $\ell$ lying over a prime $\lambda$ of $H_n$ (which has residue field $\mathbb{F}_{\ell^2}$ because $\ell$ is inert in $K$ and splits completely in $H_n/K$), letting $\operatorname{Frob}_\ell \in \operatorname{Gal}(H_n/\mathbb{Q})$ denote the Frobenius substitution at $\lambda$ over $\ell$ (inducing $x \mapsto x^\ell$ on $\mathbb{F}_{\ell^2}$), the reductions modulo $\lambda'$ satisfy

$$
y_{n\ell} \equiv \operatorname{Frob}_\ell(y_n) \pmod{\lambda'}.
$$

## Expansion

Decompose the proof following Gross (1991, Proposition 3.7) and Darmon (2004, Proposition 3.10):

- computation of the Galois group $\operatorname{Gal}(H_{n\ell}/H_n)$ as cyclic of order $\ell + 1$ (for $n \ge 1$ when $D_K \ne -3, -4$, where $u_K = 1$);
- action of the Hecke correspondence $T_\ell$ on the divisor $(x_n)$ on $X_0(N)$, identifying $T_\ell(x_n)$ with the sum of the $\ell + 1$ conjugates of $x_{n\ell}$ under $\operatorname{Gal}(H_{n\ell}/H_n)$ via Shimura reciprocity;
- equivariance of the modular parametrization $\varphi \colon X_0(N) \to E$ under $T_\ell$ (acting as multiplication by $a_\ell(E)$ on $E$), yielding item 1;
- reduction modulo $\ell$ of the cyclic $\ell$-isogeny between $\mathcal{O}_{n\ell}$-CM and $\mathcal{O}_n$-CM elliptic curves via the Eichler–Shimura congruence relation, yielding item 2.

## Depends on

- [Modular parametrization of an elliptic curve over $\mathbb{Q}$](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md), for the modular parametrization $\varphi \colon X_0(N) \to E$
- [The Heegner point of an elliptic curve over an imaginary quadratic field](../../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for the Heegner point construction on $E$
- [Shimura reciprocity law for Heegner points on X_0(N)](shimura-reciprocity-for-heegner-points.md), for rationality over $H_n$ and the action of $\operatorname{Gal}(H_{n\ell}/H_n)$
- [Ring Class Field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for the ring class fields $H_n$

## Proof depends on

- [Shimura reciprocity law for Heegner points on X_0(N)](shimura-reciprocity-for-heegner-points.md), identifying the conjugates of $x_{n\ell}$ with the $\ell$-isogenous neighbors of $x_n$
- [Modular parametrization of an elliptic curve over $\mathbb{Q}$](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md), for Hecke equivariance $\varphi \circ T_\ell = a_\ell(E) \cdot \varphi$
- [Hecke recursion for the L-function of a Weierstrass curve over ℚ at a prime of good reduction](../../../../AlgebraicGeometry/elliptic-curves/l-functions-of-elliptic-curves/lfunction-apply-prime-pow-add-two-of-has.md), for the Hecke eigenvalue $a_\ell(E)$ at good primes $\ell \nmid N$

## Sources

- Benedict H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and Arithmetic* (Durham, 1989), LMS Lecture Note Series 153, Cambridge University Press, 1991, pp. 235–256, Proposition 3.7, pp. 239–240.
- Henri Darmon, [*Rational Points on Modular Elliptic Curves*](https://doi.org/10.1090/cbms/101), CBMS Regional Conference Series in Mathematics 101, AMS, 2004, Chapter 3, §3.3, Proposition 3.10, pp. 35–36.
