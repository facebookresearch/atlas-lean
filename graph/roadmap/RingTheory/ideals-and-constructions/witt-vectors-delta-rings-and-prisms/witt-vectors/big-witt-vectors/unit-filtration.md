# Successive quotients of the power series unit filtration

Let $A[[t]]$ be the ring of formal power series in $t$ over a commutative ring $A$ with identity. For each integer $m\geq 1$, the series congruent to $1$ modulo $t^m$ form a subgroup

$$
U_m(A)=1+t^m A[[t]]\ \leq\ A[[t]]^\times.
$$

These subgroups satisfy $U_{m+1}(A)\leq U_m(A)$. Writing $[t^m]f$ for the coefficient of $t^m$ in $f$, there is a group isomorphism

$$
U_m(A)/U_{m+1}(A)\ \longrightarrow\ (A,+),\qquad
fU_{m+1}(A)\ \longmapsto\ [t^m]f.
$$

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Quotient group by a normal subgroup](../../../../../GroupTheory/group-basics/quotient-group.md)
- [Isomorphism of groups](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Reduction of power series units modulo a power of the variable](reduction-of-series-units.md)
- [An additive block of coefficients of a power series unit](additive-block-of-series-coefficients.md)
- [Units of the power series ring](../../../../formal-power-series/units-order-and-completion/unit-criterion.md) — the constant coefficient criterion.
- [Power series vanishing to order k lie in the k-th power of the variable ideal](../../../../formal-power-series/power-series-quotients-and-subrings/mem-pow-span-x-of-coeff-eq-zero.md) — ideal membership from vanishing coefficients, in one variable.
- [First isomorphism theorem for groups](../../../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/PowerSeries/Basic.lean`, lines 54–77 and 153–155, for the power series, coefficient and variable conventions. The filtration and its successive quotients are derived here.
