# Normal limit for Rosenbaum's bounding sums

**Theorem (Zhao, Section 2, equation (2.4), in unnormalized form).** Fix $0<p<1$. For each number of pairs $I$, let $q_{I,1},\ldots,q_{I,I}$ be fixed nonnegative scores, not all zero. Let $B_{I,1},\ldots,B_{I,I}$ be independent Bernoulli variables with success probability $p$, and put $S_I=\sum_{i=1}^I q_{I,i}B_{I,i}$. If

$$\frac{\max_{1\le i\le I}q_{I,i}^{2}}{\sum_{i=1}^{I}q_{I,i}^{2}}\longrightarrow 0\qquad (I\to\infty),$$

then

$$\frac{S_I-p\sum_{i=1}^{I}q_{I,i}}{\sqrt{p(1-p)\sum_{i=1}^{I}q_{I,i}^{2}}}\xrightarrow{\mathrm{d}}\mathcal{N}(0,1).$$

At a fixed sensitivity parameter $\Gamma\ge 1$, the upper bounding sum uses $p=\Gamma/(1+\Gamma)$ and the lower bounding sum uses $p=1/(1+\Gamma)$.

## Sources

- Q. Zhao, *On sensitivity value of pair-matched observational studies*, arXiv:1702.03442v2 (2017), Section 2, pp. 3–4, the construction of the bounding distributions immediately before equation (2.3), and p. 4, equation (2.4) and its following score condition. <https://arxiv.org/abs/1702.03442v2>
