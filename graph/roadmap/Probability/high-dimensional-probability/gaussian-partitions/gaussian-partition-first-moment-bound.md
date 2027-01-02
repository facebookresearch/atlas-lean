# The Gaussian propeller bound for partition first moments, as a statement

This is the statement that, for all positive integers $d$ and $k$, all measurable sets $(A_i)_{i<k}$ such that $\gamma_d$-almost every point belongs to exactly one of them satisfy the inequality below, where $\gamma_d=N(0,I_d)$ on Euclidean $\mathbb R^d$ and $b_i=\int_{A_i}x\,d\gamma_d(x)$, without dividing by the measure of the cell. Empty cells and unequal cell masses are allowed.

$$\sum_{i<k}\|b_i\|_2^2\le\frac9{8\pi}.$$

The separate [planar propeller statement](gaussian-propeller-attains-bound.md) concerns equality for $d\ge2$ and $k\ge3$.

Heilman, Jagannath and Naor (2013) proved the bound for every measurable partition of $\mathbb R^3$, which "settles positively the 3-dimensional Propeller Conjecture of Khot and Naor (FOCS 2008)" (Discrete Comput. Geom. 50 (2013), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "The Gaussian propeller bound in every dimension" (September 24, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

## Remarks

The source's claims beyond the statement above. OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf) (24 September 2026), abstract. The source is a preprint; no published version is listed.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).

## Expansion

Separate the reduction to partitions determined by finitely many linear scores from the estimate on the resulting moment optimization. Track the measurable partition condition through the reduction, including empty cells and ties, and preserve the unnormalized moments when comparing dimensions and numbers of cells. The planar construction concerns the matching value, not the upper bound.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.GaussianPropeller.all_partitions` in the challenge file [lean/ComparatorChallenges/GaussianPropeller.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.lean#L32-L39), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.json), which permits only the axioms propext, Quot.sound and Classical.choice; this page states the first conjunct of `AllPartitions`.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/096.md)
- S. Heilman, A. Jagannath and A. Naor, "Solution of the propeller conjecture in $\mathbb R^3$", *Discrete & Computational Geometry* 50 (2013), 263–305, <https://doi.org/10.1007/s00454-013-9530-0>: abstract; read in [arXiv:1112.2993v2](https://arxiv.org/abs/1112.2993v2).
- OpenAI, "The Gaussian propeller bound in every dimension", September 24, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf>. The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
