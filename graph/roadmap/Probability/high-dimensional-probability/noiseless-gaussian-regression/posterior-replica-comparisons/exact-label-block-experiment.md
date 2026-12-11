# Gaussian exact-label message and independent side experiment

Let $S$ have probability law $p$ on Euclidean $\mathbb R^d$. Given natural $k,\ell$ and an integer $N\ge1$, take $k$ independent standard Gaussian rows $A$, independent of $S$. Draw a message $W\in\{0,\ldots,N-1\}$ by a Markov kernel of $(A,AS)$. Append $\ell$ independent standard Gaussian rows $B$ independently of $(S,A,W)$, and expose $(B,BS)$. Use conditional information $I(S;W\mid B,BS)$ defined by KL against the product of the two conditional marginals. The finite message entropy $H(W)$ is $-\sum_w p_W(w)\log p_W(w)$, in nats, with zero summand at zero mass.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)

## Proof depends on

None.

## Sources

- [Pinned signal–message law, independent side law, entropy and conditional KL](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L24-L76)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, §1 before Theorem 1.1, pp. 2–3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
