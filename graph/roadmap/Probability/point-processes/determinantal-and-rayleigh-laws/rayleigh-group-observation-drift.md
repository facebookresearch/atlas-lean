# Countable observation drift for strongly Rayleigh laws

Let $\Gamma$ be a countable group with identity $e$ and $\mu$ a probability law on $\{0,1\}^\Gamma$. Use the left shift $(g\cdot y)_j=y_{g^{-1}j}$. With a fixed surjective enumeration $k\mapsto\gamma_k$ of $\Gamma$, put $F_n=\{e\}\cup\{\gamma_k:k<n\}$ and $S_{i,n}=iF_n$. For an observation field $y\in\mathbb R^\Gamma$ and $t\ge 0$, tilt the marginal of $\mu$ on $S_{i,n}$ by the field $y_j-t/2$ and take the mean of the bit at $i\in S_{i,n}$. Define $b_i(t,y)$ as the limsup of those means as $n\to\infty$.

The field $b$ is jointly measurable in $(t,y)$ and $0\le b_i(t,y)\le 1$. If the finite marginals of $\mu$ are strongly Rayleigh, $D\ge 0$, and $|y_j-y'_j|\le D$ for all $j$, then

$$
|b_i(t,y)-b_i(t,y')|\le D/2\quad\text{for every }i.
$$

If $\mu$ is invariant under all left shifts, $b(t,g\cdot y)=g\cdot b(t,y)$ for every $g,t,y$. The comparison bounds the difference of the two fields; neither field is required to be bounded. The limsup defines a pointwise version, including at fields that are not drawn from any observation law.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)
- [Finite exponential tilt and its coordinate means](finite-external-field-response.md)

## Proof depends on

- [Finite strongly Rayleigh response and a uniform Lipschitz bound](finite-rayleigh-response.md)

## Sources

- OpenAI Math, [`GroupDrift.lean`, lines 14–86](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupDrift.lean#L14-L86), `groupDrift`, the measurable and unit-interval bounds, `groupDrift_response_of_finite_response` and `groupDrift_leftTranslate`.
- OpenAI Math, [`FiniteMarginalObservation.lean`, lines 76–138](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/FiniteMarginalObservation.lean#L76-L138), observation field including a possibly unobserved target; [`GroupExhaustion.lean`, lines 19–92](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupExhaustion.lean#L19-L92), finite exhaustion and its left translates.
- [Documented check, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L15641-L15671) of the fixed StronglyRayleighDPP proof; these drift facts are used in [`GroupSampler.factor_of_innovation_law`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/GroupSampler.lean#L22-L43).
