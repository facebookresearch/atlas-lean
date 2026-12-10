# A finite module vanishing at a prime vanishes after inverting one element

Suppose $M$ is finitely generated over a commutative ring $R$ with identity. Fix a prime ideal $P$ such that $M_P=0$. There exists $f\in R\setminus P$ for which $M_f=0$, where $M_f$ denotes localization at the powers of $f$. The choice is a single element for the whole module, not a separate denominator for each vector.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00L2](https://stacks.math.columbia.edu/tag/00L2), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, proof of Lemma 10.40.5, converse inclusion, where a common localization kills the finite generating family.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LocalizedModule.exists_subsingleton_away](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L221 "LocalizedModule.exists_subsingleton_away").
