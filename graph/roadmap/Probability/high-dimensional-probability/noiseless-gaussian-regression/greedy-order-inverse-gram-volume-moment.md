# Greedy-order inverse Gram-volume moment under all-scale ball control

Let $d,k$ be natural numbers with $d\ge1$, $k\ge3$, and $10k\le(d-1)/2$. Let $\nu$ be a probability law on Euclidean $\mathbb R^d$ such that for every $x\in\mathbb R^d$ and $r>0$,

$$\nu(B(x,r))\le r^{(d-1)/2},$$

where $B(x,r)$ is the open ball. Fix $u\in\mathbb R^d$ and let $Z_1,\ldots,Z_k$ have joint law $\nu^{\otimes k}$. Set $Y_i=Z_i-u$ and $V=(\det(\langle Y_i,Y_j\rangle)_{i,j=1}^k)^{1/2}$.

Let $G_u$ be the event that the given order is greedy: at each $i$, the distance of $Y_i$ to $\operatorname{span}(Y_1,\ldots,Y_{i-1})$ is at least the distance of every $Y_j$ with $j\ge i$ to that same span. The initial span is $\{0\}$; ties are allowed. Put

$$E_{d,k}=k\left(k\log 5+\frac{d-1}{2}\log 3\right)+k^2\log 2.$$

Then the extended nonnegative integral satisfies

$$\int_{G_u}(V^{-1})^k\,d\nu^{\otimes k}\ \le\ e^{E_{d,k}}3^k.$$

The reciprocal is extended at zero. The integrand is taken as zero outside $G_u$; this is not an expectation conditional on $G_u$. There is no support or density bound on $\nu$.

## Proof outline

The square root of the Gram determinant is the product of the Gram–Schmidt residual lengths, including when a residual vanishes. Clip each residual length below at $\varepsilon>0$ before taking reciprocal powers. On $G_u$, partition by the dyadic bins of these clipped lengths. The pinned bin estimate bounds the clipped inverse moment on each bin by $e^{E_{d,k}}$ times a product of one-index weights. Its bound on the bin measure uses the all-center open-ball hypothesis with the preceding translated vectors fixed and integrates successively against the product law. The sum of the one-index weights over the integer bins is $3$, giving the bound $e^{E_{d,k}}3^k$ uniformly in $\varepsilon$.

Take $\varepsilon=2^{-L}$ and let $L\to\infty$. The clipped product tends pointwise to the Gram volume, so its extended inverse power tends to $(V^{-1})^k$, also at $V=0$. Measurability of the greedy event and the clipped integrands permits Fatou's lemma, giving the displayed bound without dividing by a real zero determinant.

## Sources

- [Fixed-release greedy-order and clipped moment estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L15-L47) and [passage to the exact inverse](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L69-L106), `lintegral_greedy_raw_le`.
- [Gram-volume factorization](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/GramVolume.lean#L61-L77) and [dyadic bin estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/ClippedMoments.lean#L140-L149).
- The greedy-order estimate is used in the proof of the [named inverse-volume theorem](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/Main.lean#L15-L28), via `lintegral_raw_le`. The [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianInformation.json) names the final inverse-volume theorem, not the greedy-order estimate separately.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision fd4aeeb2), which we have not read; we have not checked the statement against a source.
