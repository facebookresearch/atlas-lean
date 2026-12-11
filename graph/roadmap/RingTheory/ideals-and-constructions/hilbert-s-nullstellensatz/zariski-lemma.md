# Zariski's lemma

Let $k$ be a field and let $R$ be a $k$-algebra that is finitely generated as a $k$-algebra, so that $R = k[x_1, \dots, x_n]$ for finitely many elements $x_1, \dots, x_n \in R$. If $R$ is a field, then $R$ is a finite extension of $k$: it is finite-dimensional as a vector space over $k$.

## Remarks

- Altman and Kleiman call this result the Zariski Nullstellensatz. Milne states it in the form that a field $K$ containing $k$ and finitely generated as a $k$-algebra is algebraic over $k$, and notes after the proof that such a $K$ is then finitely generated as a $k$-module.
- The credited Mathlib declaration has weaker hypotheses: $k$ may be any Jacobson ring $A$, and then a field that is a finitely generated $A$-algebra is finitely generated as an $A$-module. Altman and Kleiman note that every field is a Jacobson ring (see [Jacobson rings](../../commutative-rings/jacobson-rings/README.md)).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>: Theorem (15.4) (Zariski Nullstellensatz), p. 90, with its first proof; finitely generated algebras, (4.5), p. 19; fields are Jacobson rings, (15.20), p. 93.
- J. S. Milne, *Algebraic Geometry*, version 6.10 (November 11, 2024), <https://www.jmilne.org/math/CourseNotes/AG.pdf>: Lemma 2.12 (Zariski's Lemma) and the remark after its proof, p. 40.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`finite_of_finite_type_of_isJacobsonRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L691 "finite_of_finite_type_of_isJacobsonRing").
