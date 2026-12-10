# A module has finite length iff it is both Artinian and Noetherian

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Then $M$ is both Artinian and Noetherian if and only if $M$ has finite length. Here $M$ is *Noetherian* if every submodule of $M$ is finitely generated, equivalently, by [A module is Noetherian iff every increasing chain of submodules stabilizes](../noetherian-acc.md), if every ascending chain of submodules of $M$ stabilizes; and $M$ has *finite length* if it has a composition series, a finite chain of submodules

$$
M = M_0 \supsetneq M_1 \supsetneq \cdots \supsetneq M_m = 0
$$

whose successive quotients $M_{i-1}/M_i$, $1 \le i \le m$, are simple modules. The zero module has finite length, with the composition series of length $m = 0$.

## Remarks

- The source defines the length $\ell(M)$ as the least length of a composition series of $M$, with $\ell(M) = \infty$ when there is none (19.1), p. 112; by its Jordan–Hölder theorem (19.3), p. 112, all composition series of $M$ have the same length. The page [Length of a module](../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md) defines length as a supremum of lengths of chains of submodules and records that it is finite exactly when $M$ has a composition series.
- Mathlib proves the equivalence for modules over rings that need not be commutative: [finite length iff Noetherian and Artinian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FiniteLength.lean#L76 "isFiniteLength_iff_isNoetherian_isArtinian").

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Artinian module](artinian-module.md)
- [A module is Noetherian iff every increasing chain of submodules stabilizes](../noetherian-acc.md)
- [Length of a module](../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (19.6), p. 113; composition series and length are defined in (19.1), p. 112, Noetherian modules in (16.13), p. 98. Throughout the book every ring is commutative with identity, (1.1), p. 1.
