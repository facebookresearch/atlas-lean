# The cup product in singular cohomology

Let $R$ be a commutative ring with unit. For singular cochains $a$ in
degree $p$, $b$ in degree $q$, and a singular $(p+q)$-simplex
$\sigma$, define

$$
(a\smile b)(\sigma)=
a(\sigma|[v_0,\ldots,v_p])\, b(\sigma|[v_p,\ldots,v_{p+q}]).
$$

The signed coboundary rule
$\delta(a\smile b)=\delta a\smile b+(-1)^p a\smile\delta b$
induces a natural cup product on cohomology. Its unit is the class of the
constant $1$ cochain. The multiplication on $H^*(X;R)$ refers to the
graded direct sum over the degrees.

## Depends on

- [Singular cohomology with coefficients](singular-cohomology-coefficients.md)
- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.2, “Cup Product”.
