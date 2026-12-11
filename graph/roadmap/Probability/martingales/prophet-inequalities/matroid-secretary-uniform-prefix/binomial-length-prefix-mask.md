# A binomial-length uniform prefix has a Bernoulli label set

Fix an integer $n\ge 0$ and $0\le p\le 1$. Let $K$ have binomial law with parameters $n,p$, meaning $\Pr(K=k)=\binom{n}{k}p^k(1-p)^{n-k}$ for $0\le k\le n$, and let $\sigma$ be a [uniform permutation](../uniform-arrival-law.md) of $E=\{0,\ldots,n-1\}$, independent of $K$. Let $P$ be the set of the first $K$ labels of $\sigma$. For each $S\subseteq E$,

$$
\Pr(P=S)=p^{|S|}(1-p)^{n-|S|},
$$

with a factor of exponent zero interpreted as one. Equivalently the indicators of membership in $P$ are independent Bernoulli variables of parameter $p$. This is the unconditional set law; conditional on $K=k$ with positive probability the set is uniform among $k$-subsets, not generally a product law.

## Depends on

- [Uniform arrival law](../uniform-arrival-law.md)

## Proof depends on

- [The label set of a fixed-length uniform prefix](fixed-length-prefix-label-set.md)

## Sources

- OpenAI, [*One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), preprint, §7, equation (7.2), p. 24; [`integral_binomial_uniform_subset`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/BinomialMixture.lean#L84-L116) and [`predrawn_mask_prefix_integral`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/SourcePrefixLaw.lean#L28-L46), at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`.
- [MatroidSecretary kernel receipt](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json), 10 October 2026.
