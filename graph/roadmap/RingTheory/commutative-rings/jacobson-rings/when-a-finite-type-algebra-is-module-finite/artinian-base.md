# Over an Artinian base, module-finiteness is equivalent to being Artinian

Let $R$ be a commutative Artinian ring with identity, and let $A$ be a commutative unital $R$-algebra of finite type. Then

$$A\text{ is finitely generated as an }R\text{-module}\quad\Longleftrightarrow\quad A\text{ is Artinian as a ring}.$$

The finite-type assumption means that finitely many elements generate $A$ using sums and products over $R$. Module-finiteness is stronger: finitely many elements must span $A$ using $R$-linear combinations alone. Neither condition says that the underlying set is finite.

## Related results

- [A finite-dimensional algebra over a field is Artinian](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/finite-dimensional-algebra-artinian.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (19.8), p. 114, with solution on p. 225. The equivalence is posed there when the base is a field, so module-finiteness means finite vector-space dimension. The extension of the equivalence to an arbitrary commutative Artinian base is the Mathlib statement below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.finite_iff_isArtinianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Artinian.lean#L40 "Module.finite_iff_isArtinianRing").
