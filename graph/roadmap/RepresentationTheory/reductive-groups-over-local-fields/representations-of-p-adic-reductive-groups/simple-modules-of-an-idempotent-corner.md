# Simple modules of an idempotent corner

Let $R$ be an associative ring with identity and $e\in R$ an idempotent, not necessarily central.
Write $B=eRe$ for the corner ring with identity $e$. All modules are unital left modules.

For a simple $R$-module $M$ with $eM\ne 0$, the additive subgroup $eM=\{em:m\in M\}$ with the action
$b\cdot x=bx$ of $B$ is simple. The assignment $M\mapsto eM$ induces a bijection from the
isomorphism classes of such $R$-modules to the isomorphism classes of simple $B$-modules.
For $e=0$ both collections are empty.

## Expansion

For a simple $B$-module $S$, the existence of a least nonzero $R$-submodule of
$\operatorname{Hom}_B(eR,S)$, where $(rf)(x)=f(xr)$ for $r\in R$ and $x\in eR$.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Idempotent element](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Membership in an idempotent corner](membership-in-an-idempotent-corner.md), for the description of $eRe$
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Semilinear equivalences](../../../Algebra/modules/semilinear-equivalences/statement.md), for module isomorphisms over the identity ring map

## Proof depends on

- [Linear map](../../../Algebra/modules/linear-map.md), for $B$-linear maps on $eR$
- [Submodule](../../../Algebra/modules/submodule.md), for submodules of $\operatorname{Hom}_B(eR,S)$

## Sources

- Mathlib, [`IsIdempotentElem.Corner`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L552-L583 "IsIdempotentElem.Corner") and [`IsSimpleModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L57-L61 "IsSimpleModule"), for the definitions of the corner ring and a simple module only.
- For the correspondence between simple modules: J. A. Green, *Polynomial Representations of $\mathrm{GL}_n$*, Lecture Notes in Mathematics 830, Springer, 1980, §6.2 (not read; unverified).
