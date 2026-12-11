# Integrals against the image of a vector of signed measures

Let
$\mu = (\mu^{(j)})_{j \in \iota}$ be signed measures on a measurable space $S$, for a finite type
$\iota$, let $L : \mathbb{R}^\iota \to \mathbb{R}^\kappa$ be a linear map to the real functions on a
type $\kappa$ (`EuclideanSpace ℝ ι` and `EuclideanSpace ℝ κ`), and let $g : S \to [0, 1]$ be
measurable. Then the vector of the integrals of $g$ against the signed measures $(L\mu)^{(k)}$ of
`mapVector` is $L$ applied to the vector of the integrals of $g$ against the $\mu^{(j)}$:

$$
\Big( \int_S g \, d(L\mu)^{(k)} \Big)_{k \in \kappa}
  = L\Big( \Big( \int_S g \, d\mu^{(j)} \Big)_{j \in \iota} \Big),
$$

the integrals being Mathlib's integrals against vector measures.

## Sources

- derived here from the linearity of the integral in the measure.
