# Finite flat modules over local rings are finite free

Let $R$ be a commutative local ring and let $M$ be a finitely generated flat $R$-module. Then there is an integer $r\geq0$ and an $R$-module isomorphism $M\cong R^r$. The statement includes $M=0$ and permits $r=0$.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Kaplansky's theorem on projective modules over local rings](../../modules/kaplansky-projective-local-free.md)

## Proof depends on

- Stacks Lemma 10.39.11, the equational criterion of flatness cited in the proof of Lemma 10.78.5.
- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md), corresponding to the use of Stacks Lemma 10.20.1.
- The induction on the number of elements whose residue classes are linearly independent in the proof of Stacks Lemma 10.78.5.

## Expansion

Record the source-stated definition of a flat module and Stacks Lemma 10.39.11, including the equational criterion used for a relation among finitely many elements. No page for that definition or criterion is identified by these dependencies.

Record the residue-basis lifting step using Nakayama and the source's induction proving linear independence over $R$ from linear independence modulo the maximal ideal. The citation to Lemma 10.39.11 remains a proof obligation.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 10.78, Lemma 10.78.5, statement and proof; the proof cites Lemma 10.39.11 and Lemma 10.20.1.
