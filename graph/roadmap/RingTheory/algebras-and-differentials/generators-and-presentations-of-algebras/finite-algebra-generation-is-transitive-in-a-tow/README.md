# Finite algebra generation is transitive in a tower of semirings

Let $R$ and $S$ be commutative semirings and $A$ a semiring. Suppose $R\to S\to A$ gives compatible algebra structures, so the action of $R$ on $A$ agrees with the one through $S$. If $S$ is generated as an $R$-algebra by finitely many elements and $A$ is generated as an $S$-algebra by finitely many elements, then $A$ is generated as an $R$-algebra by finitely many elements. The top semiring need not be commutative; generation is as an algebra, not as a module.

## Idea

Take the images of the first set of generators together with the second set. Expressions using coefficients in the middle semiring can then be rewritten using coefficients from the base.

## Statements

- [Finite algebra generation is transitive in a tower of semirings (`Algebra.fg_trans'`)](finite-algebra-generation-is-transitive-in-a-tow.md).
- [Composites of finite-type homomorphisms of commutative rings are of finite type (`RingHom.finiteType_stableUnderComposition`)](composites-of-finite-type-homomorphisms-of-commu.md). This expresses transitivity of finite algebra generation as a property of maps rather than of a tower of algebra structures.
