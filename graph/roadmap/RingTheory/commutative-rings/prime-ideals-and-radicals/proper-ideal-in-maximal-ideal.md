# Every proper ideal of a commutative ring lies in a maximal ideal

Let $R$ be a commutative ring with identity and $\mathfrak a$ an ideal of $R$ with $\mathfrak a \ne R$. Then there is a [maximal ideal](maximal-ideal.md) $\mathfrak m$ of $R$ with $\mathfrak a \subseteq \mathfrak m$.

## Depends on

- [Maximal ideal of a commutative ring](maximal-ideal.md)
- [Ideal of a ring](../ideal.md)

## Proof depends on

- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md)

## Remarks

- The Stacks Project, Lemma 10.17.2, item (2), Tag 00E0, https://stacks.math.columbia.edu/tag/00E0, states the case $\mathfrak a = (0)$: every nonzero ring has a maximal ideal.
- Mathlib proves the statement for every semiring (for left ideals when the semiring is not commutative): [Ideal.exists_le_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maximal.lean#L79 "Ideal.exists_le_maximal").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Theorem (2.30), p. 10.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, Corollary 2.3, p. 5.
