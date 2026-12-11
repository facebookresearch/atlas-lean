# Tensoring with an algebra preserves a finite product of algebras

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $I$ be a finite index set with a given enumeration of its elements and decidable equality. For each $i\in I$, let $B_i$ be a unital associative $R$-algebra. Scalar multiplication by $S$ on each tensor product is through $A$.

The map induced by the coordinate projections is an isomorphism of $S$-algebras:

$$A\otimes_R\Bigl(\prod_{i\in I}B_i\Bigr)\;\xrightarrow{\ \sim\ }\;\prod_{i\in I}(A\otimes_R B_i).$$

The finiteness is on the index set, not on $A$ or the factors. The statement allows the empty family, with the empty product interpreted as the one-element semiring.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (8.13), p. 51, for preservation of direct sums of modules by tensor product. The finite-product isomorphism preserving algebra multiplication, in the semiring setting above, is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.piRight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L52 "Algebra.TensorProduct.piRight").
