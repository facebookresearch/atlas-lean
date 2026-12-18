# Changing scalars in a chosen standard étale presentation

Suppose $S$ and $T$ are commutative unital algebras over a commutative ring $R$ with identity. Give $S$ a standard étale presentation over $R$ with polynomials $f,g\in R[X]$ and distinguished element $x\in S$. This gives a [standard étale presentation](a-chosen-standard-etale-presentation.md) of $T\otimes_R S$ over $T$. Its polynomials are the images of $f,g$ under $R[X]\to T[X]$ and its distinguished element is $1\otimes x$. No flatness is assumed for $R\to T$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.144.2(2), Tag 00UC](https://stacks.math.columbia.edu/tag/00UC), for the polynomial presentation after arbitrary base change. The pinned construction also records the new distinguished element.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePresentation.baseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L355 "StandardEtalePresentation.baseChange").
