# Sharp noncyclic bound in terms of the least prime divisor

Let $G$ be a finite noncyclic group of order $n$, and let $q$ be the least prime divisor of $n$. Then

$$
\psi(G)\leq
\frac{(q^3-q+1)(q+1)}{q^5+1}\,\psi(C_n).
$$

Equality holds if and only if there is a positive integer $m$ such that $n=q^2m$, $\gcd(m,q!)=1$, and

$$
G\cong(C_q\times C_q)\times C_m.
$$

Since $q$ is the least prime divisor of $n=q^2m$, no prime smaller than $q$ divides $m$. Thus the condition $\gcd(m,q!)=1$ says exactly that $q$ does not divide $m$.

## Depends on

- [Sum of element orders](sum-of-element-orders.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)

## Proof depends on

- [Coprime multiplicativity](direct-product-equality.md)
- [Cyclic prime-power formula](cyclic-prime-power-formula.md)
- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)
- [Element orders in cosets of a normal cyclic Sylow subgroup](../element-orders/orders-in-cyclic-sylow-cosets.md)

## Expansion

The coset order formula gives the element-by-element calculation for a split extension with a normal cyclic Sylow subgroup: a centralizing complement element gives a product of orders, while a noncentralizing one leaves only the complement element's order. What remains is to justify the large-element reduction at the sharp least-prime threshold, complete the induction and the noncyclic prime-power cases, and show that equality forces the stated direct product.

## Sources

- M. Herzog, P. Longobardi and M. Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, Journal of Pure and Applied Algebra **222** (2018), 1628–1642.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem B.
