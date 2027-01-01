# An additive block of coefficients of a power series unit

Let $A$ be a commutative ring with identity. For each integer $j\ge1$,
let $U_j(A)=1+t^jA[[t]]$ under multiplication of formal power series.
Write $[t^i]f$ for the coefficient of $t^i$ in $f$.

For integers $1\le m<n\le 2m$, the map

$$
U_m(A)\longrightarrow (A^{n-m},+),\qquad
f\longmapsto \bigl([t^i]f\bigr)_{m\le i<n}
$$

is a surjective group homomorphism with kernel $U_n(A)$. Addition on
the target is coordinatewise. In particular, $n=m+1$ gives the map
$f\mapsto [t^m]f$ to $(A,+)$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Kernel of a homomorphism from a group](../../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Reduction of power series units modulo a power of the variable](reduction-of-series-units.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Vanishing of the lower coefficients implies membership in a power of the variable ideal](../../../../formal-power-series/power-series-quotients-and-subrings/mem-pow-span-x-of-coeff-eq-zero.md)

## Expansion

Handle the last allowed block $n=2m$ without including degree $2m$
in the coefficient list.

## Sources

The block homomorphism is derived here from multiplication of formal
power series.
