# Reduction of power series units modulo a power of the variable

Let $A$ be a commutative ring with identity, $R=A[[t]]$ the formal
power series ring and $m\ge1$ an integer. Reduction modulo $t^m$ gives
a surjective group homomorphism

$$
R^\times\longrightarrow (R/(t^m))^\times,\qquad
f\longmapsto f+(t^m).
$$

Its kernel is $U_m(A)=1+t^mR$. In particular these sets are subgroups
of $R^\times$, with $U_n(A)\subseteq U_m(A)$ whenever $n\ge m$.
No locality assumption on $A$ is needed.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Kernel of a homomorphism from a group](../../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)
- [Quotient ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Units of the power series ring](../../../../formal-power-series/units-order-and-completion/unit-criterion.md)

## Expansion

Show that every representative of an invertible residue class has
invertible constant coefficient, including when $m=1$.

## Sources

The reduction statement is derived here from the constant coefficient
criterion for units.
