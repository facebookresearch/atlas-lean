# Maximum domain of attraction

For a nondegenerate distribution function $H$, the
maximum domain of attraction consists of the distribution functions $F$ for which there are
sequences $a_n>0$ and $b_n$ such that $F(b_n+a_n x)^n\to H(x)$ at every continuity point of
$H$. Nondegenerate means that $H$ is not the CDF of any point mass.

## How to use the definition

Choose the two sequences once for the parent law, **before** choosing $x$. The power is an ordinary real power with natural exponent, not CDF composition. For IID observations with CDF $F$, it is the probability that $(M_n-b_n)/a_n\le x$. This is the [continuity-point formulation of convergence in distribution](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md). A GEV limit is continuous, so in that case the test is pointwise on all of $\mathbb R$. This definition is not an assertion that the sequences exist for every $F$.

## Expansion

Statement prerequisites:

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Sources

- *QRM Tutorial*, *Extreme value theory*, [§5.1.1, slides 3–4, Definition 5.1](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=3), defines the nondegenerate limit of normalized i.i.d. maxima in the continuous-parent setting. The formulation without continuity of the parent CDF and its tail criterion are proved here.
- R. A. Davis, *Extreme Value Theory in Time Series Analysis* (2008), [slide 5](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=3), gives the CDF power limit with positive scale and centering.
