# Testing a homogeneous fraction for invertibility at a prime

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. Let $\mathfrak p$ be a prime ideal of $A$. Denote by $A_{(\mathfrak p)}$ the ring represented by fractions $a/s$ whose two entries belong to the same component and whose denominator is outside $\mathfrak p$. For $z\in A_{(\mathfrak p)}$, let $z_{\mathrm{ord}}$ be its image in the ordinary local ring $A_{\mathfrak p}$. Then

$$
 z_{\mathrm{ord}}\text{ is a unit of }A_{\mathfrak p}\quad\Longleftrightarrow\quad z\text{ is a unit of }A_{(\mathfrak p)}.
$$

The ideal $\mathfrak p$ need not be homogeneous.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.57.5 and the preceding paragraph](https://stacks.math.columbia.edu/tag/00JR), the equal-degree fractions at a point of Proj and their chart-local description. The pinned test compares units in the ordinary and homogeneous localizations at any prime.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.isUnit_iff_isUnit_val](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L569 "HomogeneousLocalization.isUnit_iff_isUnit_val").
