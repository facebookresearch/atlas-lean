# Formal étaleness of a finite product is tested on its factors

Let $R$ be a commutative ring with identity. For a finite set $I$, give each commutative ring $A_i$ an $R$-algebra structure. Then

$$
\prod_{i\in I} A_i\text{ is formally étale over }R
\quad\Longleftrightarrow\quad
A_i\text{ is formally étale over }R\text{ for every }i\in I.
$$

The set $I$ need not be nonempty, and no finiteness assumption on the individual algebras is required.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.143.3(11), Tag 00U2](https://stacks.math.columbia.edu/tag/00U2), for a binary product and ordinary étaleness.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.150.3, Tag 00UR](https://stacks.math.columbia.edu/tag/00UR), for the comparison with formal étaleness in finite presentation; the declaration uses formal étaleness for arbitrary factors and any finite index set.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 8.9, p. 108, for closure under finite products of étale algebras over a field.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.FormallyEtale.pi_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Pi.lean#L29 "Algebra.FormallyEtale.pi_iff").
