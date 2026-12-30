# Specifying a conditional law by the joint measure

Let $P$ be a measure on a measurable space $\Omega$, let $X:\Omega\to S$
and $Y:\Omega\to E$ be functions into measurable spaces, and let $K$ be
a kernel from $S$ to $E$. For a $P$-almost everywhere measurable map
$U$, write $P_U$ for the image of $P$ under a measurable version of $U$.

To say that **$Y$ has conditional law $K$ given $X$** under $P$ means
that $(X,Y)$ agrees $P$-almost everywhere with a measurable map and

$$P_{(X,Y)}=P_X\otimes K.$$

Here $\otimes$ denotes the [composition-product of a measure and a kernel](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md).
It is zero by convention if $P_X$ or $K$ is not s-finite. Neither $P$ nor
$K$ is required to have total mass one.

## Sources

- Mathlib, [`ProbabilityTheory.HasCondDistrib`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasCondDistrib.lean#L38-L41) and [`ProbabilityTheory.HasLaw`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/HasLaw.lean#L33-L41).
