# Johnson variational rate

For real $\delta$, $V_J(\delta)$ is the real infimum of

$$1 - h(\alpha) + h(u) - \alpha\, h(\beta/\alpha) - (1 - \alpha)\, h\big(\gamma/(1 - \alpha)\big)$$

over real $\alpha, \beta, \gamma, u$ with $\delta/2 < \alpha < 1/2$, $0 \le \beta < \alpha/2$,
$0 \le \gamma < (1 - \alpha)/2$ and
$\beta + \gamma < u < \min(\alpha, \alpha - \beta + \gamma, 1 - \alpha + \beta - \gamma)$
such that, with $z = 1 - 2u$, $m = 1 - 2\alpha$, $\sigma = 1 - 2\beta - 2\gamma$ and
$\eta = 1 - 2\alpha + 2\beta - 2\gamma$,

$$1 - \frac{\delta}{2\alpha(1 - \alpha)} <
\frac{(\sigma\eta - m z^2)^2}{z^2(1 - m^2)(1 - z^2)} +
\frac{(z^2 - \eta^2)(\sigma^2 - z^2)}{z^2(1 - m^2)\sqrt{1 - z^2}}.$$

Here $h$ is the binary entropy in bits, the operations are Mathlib's total ones, and a real
infimum is $0$ for an empty set or one not bounded below. For $0 < \delta < 1/2$ this is the
source's Johnson rate, whose conditions also require $0 < \delta < 1/2$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, [`ComparatorChallenges/B_BinaryCodes.lean`, lines 94–149](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L94-L149).
