# Total variation norm of discrete laws is the l1 distance of their masses

Let $X$ be a
measurable space in which singletons are measurable, and let $p$ and $q$ be probability mass
functions on $X$, with induced probability measures $\mu_p$ and $\mu_q$. Then the family
$(\lvert p(x) - q(x) \rvert)_{x \in X}$ is summable, and the total variation norm
$\lVert \mu_p - \mu_q \rVert_{TV}$ (Mathlib's `tvDist`, the total variation of the signed measure
$\mu_p - \mu_q$, which takes values in $[0, 2]$) is its sum:

$$
\lVert \mu_p - \mu_q \rVert_{TV} = \sum_{x \in X} \lvert p(x) - q(x) \rvert .
$$

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Proposition 4.2, for probability distributions on a finite set, with the total variation distance $\max_A \lvert \mu(A) - \nu(A) \rvert$, half the norm here.
