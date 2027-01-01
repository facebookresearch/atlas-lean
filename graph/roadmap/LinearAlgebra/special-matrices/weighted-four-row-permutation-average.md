# Weighted permutation average

Let $I=\{0,1,2,3\}$ and let $\nu$ be a law on the permutations of $I$: a mass function with $\nu(\pi)\ge0$ for every permutation $\pi$ and $\sum_\pi\nu(\pi)=1$. For a real $4\times4$ matrix $A$, the weighted permutation average of $A$ under $\nu$ is

$$\sum_{\pi}\nu(\pi)\prod_{i\in I}A(i,\pi(i)),$$

the expected product of the entries $A(i,\pi(i))$ when $\pi$ is drawn from $\nu$.

## Remarks

Under the uniform law, which gives each of the $24$ permutations mass $1/24$, the average is the permanent of $A$ divided by $24$, and agreement with the permanent divided by $24$ on every nonnegative matrix characterizes the uniform law. The coordinate marginals of a law, its total variation from the uniform law and the normalized $L^p$ mean $(\tfrac14\sum_j r_j^p)^{1/p}$ of a nonnegative row $r$, all from the same source, have their own pages beside this module's other declarations.

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourRowPermanent.lean#L17-L35)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
