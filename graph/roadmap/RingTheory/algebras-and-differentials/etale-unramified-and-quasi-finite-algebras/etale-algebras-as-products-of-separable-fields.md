# Étale algebras over a field are finite products of finite separable fields

Let $K$ be a field and $A$ a commutative unital $K$-algebra. Then $A$ is étale over $K$ if and only if there are a finite set $I$, finite separable field extensions $L_i/K$ for $i\in I$, and a $K$-algebra isomorphism

$$
A\;\cong\;\prod_{i\in I} L_i.
$$

Finite-dimensionality of $A$ is not a hypothesis. The empty family is allowed; its product is the zero $K$-algebra.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.143.4, Tag 00U3](https://stacks.math.columbia.edu/tag/00U3), both directions of the classification for an arbitrary algebra over a field.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 8.6(a),(c), pp. 106–107, for the field-product description in the finite-dimensional formulation.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.Etale.iff_exists_algEquiv_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Field.lean#L270 "Algebra.Etale.iff_exists_algEquiv_prod").
