# Valuation subrings of a field

Let $K$ be a field. A **valuation subring** of $K$ is a subring $V$ containing $1_K$
such that, for each $x\in K$, one has $x\in V$ or $x^{-1}\in V$. In this formulation
$0^{-1}=0$; hence the condition at zero imposes no restriction. The subring may be all of $K$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, Definition 26.1, p. 157.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Definition 10.50.1 (Tag 00I9)](https://stacks.math.columbia.edu/tag/00I9) defines valuation rings by domination and notes that a field is allowed. [Lemma 10.50.4 (Tag 00IB)](https://stacks.math.columbia.edu/tag/00IB) and [Lemma 10.50.5 (Tag 052K)](https://stacks.math.columbia.edu/tag/052K) give the equivalent criterion using $x$ and $x^{-1}$.

- Pinned formal statement: [ValuationSubring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationSubring.lean#L35 "ValuationSubring").
