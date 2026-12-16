# A valuation subring dominates any given local subring of a field

Let $K$ be a field and $A$ a local subring of $K$. There is a valuation subring $V$ of $K$ with $A\subseteq V$ for which the maximal ideal of $V$ contracts to the maximal ideal of $A$:

$$\mathfrak m_V\cap A=\mathfrak m_A.$$

No equality $K=\operatorname{Frac}(A)$ and no Noetherian hypothesis on $A$ are required.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.50.2, Tag 00IA](https://stacks.math.columbia.edu/tag/00IA), existence of a valuation ring in the given field with the stated domination.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (26.8), p. 158, for the existence and domination conclusions.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [LocalSubring.exists_le_valuationSubring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/LocalSubring.lean#L111 "LocalSubring.exists_le_valuationSubring").
