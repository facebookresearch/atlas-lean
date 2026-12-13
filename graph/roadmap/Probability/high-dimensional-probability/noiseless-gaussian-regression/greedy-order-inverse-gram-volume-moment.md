# Greedy-order inverse Gram-volume moment under all-scale ball control

Let $d,k$ be natural numbers with $d\ge1$, $k\ge3$, and $10k\le(d-1)/2$. Let $\nu$ be a probability law on Euclidean $\mathbb R^d$ such that for every $x\in\mathbb R^d$ and $r>0$,

$$\nu(B(x,r))\le r^{(d-1)/2},$$

where $B(x,r)$ is the open ball. Fix $u\in\mathbb R^d$ and let $Z_1,\ldots,Z_k$ have joint law $\nu^{\otimes k}$. Set $Y_i=Z_i-u$ and $V=(\det(\langle Y_i,Y_j\rangle)_{i,j=1}^k)^{1/2}$.

Let $G_u$ be the event that the given order is greedy: at each $i$, the distance of $Y_i$ to $\operatorname{span}(Y_1,\ldots,Y_{i-1})$ is at least the distance of every $Y_j$ with $j\ge i$ to that same span. The initial span is $\{0\}$; ties are allowed. Put

$$E_{d,k}=k\left(k\log 5+\frac{d-1}{2}\log 3\right)+k^2\log 2.$$

Then the extended nonnegative integral satisfies

$$\int_{G_u}(V^{-1})^k\,d\nu^{\otimes k}\ \le\ e^{E_{d,k}}3^k.$$

The reciprocal is extended at zero. The integrand is taken as zero outside $G_u$; this is not an expectation conditional on $G_u$. There is no support or density bound on $\nu$.

## Sources

- [Fixed-release greedy-order and clipped moment estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L15-L47) and [passage to the exact inverse](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L69-L106), `lintegral_greedy_raw_le`.
- [Gram-volume factorization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/GramVolume.lean#L61-L77) and [dyadic bin estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/ClippedMoments.lean#L140-L149).
- The greedy-order estimate is used in the proof of the [named inverse-volume theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/Main.lean#L15-L28), via `lintegral_raw_le`. The [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianInformation.json) names the final inverse-volume theorem, not the greedy-order estimate separately.
