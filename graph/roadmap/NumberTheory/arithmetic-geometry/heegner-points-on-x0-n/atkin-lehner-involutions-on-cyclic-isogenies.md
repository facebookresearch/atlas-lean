# Atkin–Lehner involutions of $X_0(N)$ on cyclic isogenies

Let $N \ge 1$ and let $d \ge 1$ be a divisor of $N$ with $\gcd(d, N/d) = 1$. For a complex elliptic curve $A$ and a cyclic
subgroup $C \subset A$ of order $N$, let $C[d]$ be the subgroup of $C$ of order $d$ and $A[d]$ the group of points of $A$ of
order dividing $d$. Then $(A[d] + C)/C[d]$ is a cyclic subgroup of order $N$ of the elliptic curve $A/C[d]$, and there is
exactly one automorphism $w_d$ of the curve $X_0(N)$ over $\mathbb{Q}$ that sends, for every pair $(A, C)$, the
[point of $(A, C)$](complex-points-of-x0-n-as-cyclic-isogenies.md) to the point of

$$\bigl(A/C[d],\ (A[d] + C)/C[d]\bigr).$$

It is an involution, $w_d \circ w_d = \mathrm{id}$, called the **Atkin–Lehner involution** of $d$; $w_1$ is the identity and
$w_N$ is the Fricke involution, which sends $(A, C)$ to $(A/C, A[N]/C)$.

## Expansion

A good expansion checks the statement against Chapter I, §2, (2.2) of the source below, and then states:

- on the pairs $(A_\tau, C_\tau)$ the rule is the action of an Atkin–Lehner matrix on the upper half-plane, so it is an automorphism of the curve over
  $\mathbb{C}$;
- an automorphism $\sigma$ of $\mathbb{C}$ sends the point of a pair $(A, C)$ to the point of $(\sigma A, \sigma C)$, a step that
  [the rationality of Heegner points](rationality-of-heegner-points.md) needs too; so $w_d$ is defined over $\mathbb{Q}$.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for the points of $X_0(N)$ and the Fricke involution
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for $X_0(N)$ over $\mathbb{Q}$

## Proof depends on

- [The exact-divisor quotient on a cyclic isogeny pair](the-exact-divisor-quotient-on-a-cyclic-isogeny-pair.md), for cyclicity and the square of the rule on pairs
- [Atkin–Lehner matrices](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/atkin-lehner-involutions/mat.md), for the matrix that induces $w_d$ on the upper half-plane

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  Chapter I, §2, (2.2) and the paragraph after it, p. 227 (not read; unverified): the involutions $w_d$ on cyclic
  isogenies, as automorphisms of $X_0(N)$ over $\mathbb{Q}$.
