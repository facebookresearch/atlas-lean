# Reduction of Heegner sections at primes dividing the level

Let $N>1$ and $K$ be imaginary quadratic of odd discriminant $D$ prime to $N$ and square modulo $4N$.
Let $x=(\phi:E\to E')$ be a Heegner point of discriminant $D$ on $X_0(N)$, $H$ the Hilbert class field
of $K$ and $\sigma\in\operatorname{Gal}(H/K)$. Put $\mathfrak n=\operatorname{Ann}_{\mathcal O_K}(\ker\phi)$.
Let $v$ be a place of $H$ above a rational prime $p\mid N$ and $e=\operatorname{ord}_p(N)$.

On the [integral model](integral-moduli-model-of-x0-n.md) over the ring of integers of $H_v$, the sections
of $x$ and $x^\sigma$ both reduce to ordinary points on the same component, namely

$$
\begin{cases}
\mathcal F_{0,e} & v\mid\overline{\mathfrak n},\\
\mathcal F_{e,0} & v\mid\mathfrak n.
\end{cases}
$$

Here a bar means conjugation in $K$, and divisibility by $v$ refers to the prime below $v$ in $K$.

## Expansion

Separate the criterion for ordinary reduction of a CM curve from the determination of the kernel in the special
fibre. III §3 uses the étale kernel in the first case and the multiplicative part of order $p^e$ in the second.

## Depends on

- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md), for the component labels
- [Galois and Atkin–Lehner action on Heegner points](../galois-and-atkin-lehner-action-on-heegner-points.md), for the isogeny and its conjugate

## Proof depends on

- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for splitting at $p$

The CM reduction criterion and the kernel calculation are the inputs in III §3. The annihilator ideal is unchanged
because $\sigma$ fixes $K$.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  I §3, p. 227; III §1, pp. 254–255, and §3, the discussion preceding Proposition (3.1) and the proposition
  with its proof, p. 256.
